module

public import LinePackings.Certificates.Direct.Order11StressFaces.Part26.Row35053Data

/-! # Gram checks for row 35053 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


private def box35053_1_start : Option (Grid 11) :=
  some (angleStart row35053Pattern row35053Cuts (194647598996347, 195077464062342))

def box35053_1_gram0 : Tree 11 := .split 9 0xa2655263321071842130321084a785312130 3 10 (-94845968407415) (.split 0 0x0 1 10 (69042738373508) (.close 18 0xa182a17282a1a2818271a2512130321021a771a4a274a78171a4a78171a4a78171a4a781) (.close 9 0xa18585a1853181a5a18585a1853181a5a185)) (.close 4 0xa65464a354a3a653)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 32000 in
private theorem box35053_1_gram0_checked : box35053_1_gram0.checkToFrom row35053Orientation.signs (fun _ => false) box35053_1_start = true := by
  decide +kernel

def box35053_1 : CoherenceTree 11 := .box box35053_1_gram0

theorem box35053_1_checked : box35053_1.withAngles row35053Pattern row35053Orientation.signs row35053Cuts
    (fun _ _ => false) (194647598996347, 195077464062342) = true := box35053_1_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
