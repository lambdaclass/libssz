#!/usr/bin/env bash
# Checks that the manifests are ready to release version X.Y.Z:
#
#   .github/scripts/check-release-version.sh X.Y.Z
#
# - the four published crates are at X.Y.Z;
# - every dependency on them, in the workspace and in fuzz/, requires X.Y.Z;
# - no published crate has a versioned dev-dependency on another. The crates depend on
#   libssz-derive, whose tests use them: with a version, that cycle cannot be published.
#
# Reads the manifests through `cargo metadata --no-deps`, which resolves nothing, so it also
# reports versions that Cargo could not resolve. Needs jq.
set -euo pipefail

version="${1:?usage: $0 X.Y.Z}"
cd "$(dirname "$0")/../.."

metadata=$(
  for manifest in Cargo.toml fuzz/Cargo.toml; do
    cargo metadata --no-deps --format-version 1 --manifest-path "$manifest"
  done
)
problems=$(jq -rs --arg version "$version" '
  ["libssz-derive", "libssz", "libssz-merkle", "libssz-types"] as $published
  | [.[].packages[]] as $packages
  | ($published - [$packages[].name] | .[] | "\(.): not found in the workspace"),
    ($packages[] | . as $package | IN(.name; $published[]) as $is_published
      | (select($is_published and .version != $version)
          | "\(.name): version is \(.version), not \($version)"),
        (.dependencies[] | select(IN(.name; $published[]))
          | if $is_published and .kind == "dev"
            then select(.req != "*")
              | "\($package.name): the dev-dependency on \(.name) must have a path and no version"
            else select(.req != "^" + $version)
              | "\($package.name): requires \(.name) \(.req), not ^\($version)"
            end))
' <<< "$metadata")

if [ -n "$problems" ]; then
  echo "$problems" >&2
  echo "The manifests are not ready to release $version" >&2
  exit 1
fi
echo "All manifests are at $version"
