module

public import LinePackings.Certificates.Direct.Order11StressFaces.Part26.Row35053Data

/-! # Gram checks for row 35053 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


private def box35053_0_start : Option (Grid 11) :=
  some (angleStart row35053Pattern row35053Cuts (194217733930352, 194647598996347))

def box35053_0_gram0 : Tree 11 := .split 10 0xa2655263321071842130321084a7a18585312130 3 10 (-94090350652408) (.split 0 0x0 1 10 (68362076356637) (.close 17 0x21a7a26571a4a2835263a78182712130321021a771a4a274a78171a4a78171a4a781) (.close 7 0x853181a585a1853181a5a18585a1)) (.close 4 0xa65464a354a3a653)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 32000 in
private theorem box35053_0_gram0_checked : box35053_0_gram0.checkToFrom row35053Orientation.signs (fun _ => false) box35053_0_start = true := by
  decide +kernel

def box35053_0 : CoherenceTree 11 := .box box35053_0_gram0

theorem box35053_0_checked : box35053_0.withAngles row35053Pattern row35053Orientation.signs row35053Cuts
    (fun _ _ => false) (194217733930352, 194647598996347) = true := box35053_0_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
