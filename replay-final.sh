#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
LEAN=${LEAN:-lean}; D=$(mktemp -d); trap 'rm -rf "$D"' EXIT
export LEAN_PATH="$D"
"$LEAN" --version
for f in AcceptanceProfiles AcceptanceWeakGround AcceptanceGenerators AcceptanceOmission AcceptanceThreeLayers FranklRankThreeCore AcceptancePairBalance AcceptanceProfileBalance AcceptanceLeafCount AcceptanceTerminalCap AcceptanceNoThree AcceptancePredecessor AcceptanceLocalTwins AcceptanceDouble AcceptanceRankTransfer AcceptanceRankAssemblyGround AcceptanceMinimalUniform AcceptanceUniformGateway AcceptanceSingle AcceptanceSelected AcceptanceNoise AcceptanceTicketFibers AcceptanceSlotAdapter AcceptanceSchedule AcceptancePick AcceptanceLineBudget AcceptanceEnumerate FranklRankTwoCore AcceptanceEnumeratedStrict AcceptanceActualTickets FranklHeightSix; do
  sha256sum "$f.lean"
  echo "lean -DwarningAsError=true -o <clean-dir>/$f.olean $f.lean"
  "$LEAN" -DwarningAsError=true -o "$D/$f.olean" "$f.lean"
done
echo 'FULL CLEAN REPLAY EXIT 0'
