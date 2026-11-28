module

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36652Data

/-! # Gram checks for row 36652 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


private def box36652_7_start : Option (Grid 11) :=
  some (angleStart row36652Pattern row36652Cuts (198516384590305, 199376114722296))

def box36652_7_gram0 : Tree 11 := .close 69 0x908498639063806393a260a2a6903290a254a06393a290a2a49260529041504142a0a690329093a7658775a49754a2549154a0737063a492a0926052954240819041504142106587a3877495748575a4a8549754a25491548063a49260529542758165814081a051421074854285a1852185718361838073a86375637463826343815081408195415041

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 32000 in
private theorem box36652_7_gram0_checked : box36652_7_gram0.checkToFrom row36652Orientation.signs (fun _ => false) box36652_7_start = true := by
  decide +kernel

def box36652_7 : CoherenceTree 11 := .box box36652_7_gram0

theorem box36652_7_checked : box36652_7.withAngles row36652Pattern row36652Orientation.signs row36652Cuts
    (fun _ _ => false) (198516384590305, 199376114722296) = true := box36652_7_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
