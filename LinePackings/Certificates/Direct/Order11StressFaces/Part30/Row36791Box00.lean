module

public import LinePackings.Certificates.Direct.Order11StressFaces.Part30.Row36791Data

/-! # Gram checks for row 36791 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


private def box36791_0_start : Option (Grid 11) :=
  some (angleStart row36791Pattern row36791Cuts (194217733930352, 195937194194333))

def box36791_0_gram0 : Tree 11 := .split 19 0x60824091a041a387906380636082876276838063608287624091768361948754a15471548451 1 6 (42771501251195) (.close 83 0x706363826072705275427632703263915081504186a042808160316032a7549742a640a63286318661a4806384a2a0826082754284916391a041973186a0a2809860a360316064304230712071a842a640a632862186a27661a470947683a1638063a0826082a062639143919061a0418160316064304096a27661a47683a163806360826391439190619031a28031606430409661a4a0838063639143919061903131606410) (.close 22 0x9742926197319160716031609210421070547683716261524091906150619031502131602186615265912160)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 32000 in
private theorem box36791_0_gram0_checked : box36791_0_gram0.checkToFrom row36791Orientation.signs (fun _ => false) box36791_0_start = true := by
  decide +kernel

def box36791_0 : CoherenceTree 11 := .box box36791_0_gram0

theorem box36791_0_checked : box36791_0.withAngles row36791Pattern row36791Orientation.signs row36791Cuts
    (fun _ _ => false) (194217733930352, 195937194194333) = true := box36791_0_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
