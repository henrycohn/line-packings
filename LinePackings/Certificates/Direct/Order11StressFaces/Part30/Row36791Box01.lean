module

public import LinePackings.Certificates.Direct.Order11StressFaces.Part30.Row36791Data

/-! # Gram checks for row 36791 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


private def box36791_1_start : Option (Grid 11) :=
  some (angleStart row36791Pattern row36791Cuts (195937194194333, 196796924326324))

def box36791_1_gram0 : Tree 11 := .split 19 0xa38761a46082876264807683806360828762768380636082a0418754a1548063608240918451 1 6 (36126000866048) (.close 67 0x8541816084105497408674a561a4a584806384a26082754263918451973186a08160316064304230712071a842a640a632862186a27661a47683a16381638063a082608287626391439186a031606430a27661a47683a06380636082a0726391439140919061a280a3603160643070a6a27661a47683a0838063639143914091906131606410) (.close 34 0xa7547492754292619731a5807160921042102196925470547683806371626152639150914091a0619061a04131607120421070a621864086a163615265916491a0612160)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 32000 in
private theorem box36791_1_gram0_checked : box36791_1_gram0.checkToFrom row36791Orientation.signs (fun _ => false) box36791_1_start = true := by
  decide +kernel

def box36791_1 : CoherenceTree 11 := .box box36791_1_gram0

theorem box36791_1_checked : box36791_1.withAngles row36791Pattern row36791Orientation.signs row36791Cuts
    (fun _ _ => false) (195937194194333, 196796924326324) = true := box36791_1_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
