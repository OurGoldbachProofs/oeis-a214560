import Conjectures.EmberEdisonNumberTheory.OaiVojtaLongWittJets.Geometry_JetCounting_UniformConcentration
import Conjectures.EmberEdisonNumberTheory.OaiVojtaLongWittJets.Geometry_JetCounting_SimplexConcentration
import Conjectures.EmberEdisonNumberTheory.OaiVojtaLongWittJets.Geometry_JetCounting_DimensionEstimate

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

namespace OAI.NumberTheory.Vojta.Geometry.Jacobian.Count

theorem long_jets' : LongJets' := of_concentration concentration

theorem long_jets : LongJets := long_jets'.weaken

end OAI.NumberTheory.Vojta.Geometry.Jacobian.Count
