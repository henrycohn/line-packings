module

public import LinePackings.Certificates.Direct.Order11StressFaces.Part16.Row29668Data

/-! # Gram checks for row 29668 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


private def box29668_0_start : Option (Grid 11) :=
  some (angleStart row29668Pattern row29668Cuts (194217733930352, 195937194194333))

def box29668_0_gram0 : Tree 11 := .split 21 0x703232102153213032102153502121303210215321303210215321303210619497647154914343909460 0 7 (97053425471555) (.close 9 0x765454624290657054709270974076407620) (.split 0 0x0 1 7 (-70933171199250) (.close 12 0x619091606194917461747164975497835471735197417621) (.close 21 0x943143a991a797a5a475a375a175a7819741a175a493a352a781a281a175a7819540a185857154718271))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 32000 in
private theorem box29668_0_gram0_checked : box29668_0_gram0.checkToFrom row29668Orientation.signs (fun _ => false) box29668_0_start = true := by
  decide +kernel

def box29668_0 : CoherenceTree 11 := .box box29668_0_gram0

theorem box29668_0_checked : box29668_0.withAngles row29668Pattern row29668Orientation.signs row29668Cuts
    (fun _ _ => false) (194217733930352, 195937194194333) = true := box29668_0_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
