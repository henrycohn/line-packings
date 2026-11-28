module

public import LinePackings.Certificates.Direct.Order11StressFaces.Part26.Row35053Data

/-! # Gram checks for row 35053 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


private def box35053_3_start : Option (Grid 11) :=
  some (angleStart row35053Pattern row35053Cuts (195507329128337, 195937194194333))

def box35053_3_gram0 : Tree 11 := .split 10 0xa265526332102130321021303210213032108531 3 10 (-96362820814062) (.split 0 0x0 1 10 (70402694234837) (.close 27 0xa4212130321042a721a7a287a265526382712130321021a771a4a274a78171a4a78171a4a78171a4a78171a4a78171a4a781718484a1) (.split 18 0x80a4a05454a1a490a05454a1a490a05484a1a490a185a05450a485a154a1a051a185a041 3 10 (-143079038896383) (.close 35 0x2163615353626352528121a0a23061a5328585a4a254a0548193a083a6538453825385a154a143a1a3414031a49080a4a05498a391a3a183a083845354a143a1a381a251a130) (.close 35 0xa18585a3856386216150213086205310321086a5326585a460a450a480a38493a65354a182514031a4902150a1405310521043a585a450a4a054a08354a1a49080a998a3a083))) (.close 4 0xa65464a354a3a653)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 32000 in
private theorem box35053_3_gram0_checked : box35053_3_gram0.checkToFrom row35053Orientation.signs (fun _ => false) box35053_3_start = true := by
  decide +kernel

def box35053_3 : CoherenceTree 11 := .box box35053_3_gram0

theorem box35053_3_checked : box35053_3.withAngles row35053Pattern row35053Orientation.signs row35053Cuts
    (fun _ _ => false) (195507329128337, 195937194194333) = true := box35053_3_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
