module

public import LinePackings.Certificates.Direct.Order11StressFaces.Part26.Row35053Data

/-! # Gram checks for row 35053 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


private def box35053_2_start : Option (Grid 11) :=
  some (angleStart row35053Pattern row35053Cuts (195077464062342, 195507329128337))

def box35053_2_gram0 : Tree 11 := .split 12 0x756252633210a26552632130321021303210853121303210 3 10 (-95603459572558) (.split 0 0x0 1 10 (69722602557865) (.close 29 0x328782a53275a2657583526373827352853282a18271a2512130321021a775a471a4a274a78171a4a78171a4a78171a4a781718485a184a154a1) (.split 23 0xa490a054a08354a18051a490a054a08385a154a18051a490a185a05485a1a381a18550a485a154a1a051a185a041 3 10 (-142850437011446) (.close 26 0x42a0a490a230428784a5328585a4a054a0838453825385a154a143a180a1a251a3414031a490a054a183a08354a143a1a381a130) (.close 36 0x428784a5428585a354a35263425382618521a49061502150862053105210321085a460a450a4a05486a380a38493a08354a18251a4902150521086a980a943a550a498a3a083a653))) (.close 4 0xa65464a354a3a653)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 32000 in
private theorem box35053_2_gram0_checked : box35053_2_gram0.checkToFrom row35053Orientation.signs (fun _ => false) box35053_2_start = true := by
  decide +kernel

def box35053_2 : CoherenceTree 11 := .box box35053_2_gram0

theorem box35053_2_checked : box35053_2.withAngles row35053Pattern row35053Orientation.signs row35053Cuts
    (fun _ _ => false) (195077464062342, 195507329128337) = true := box35053_2_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
