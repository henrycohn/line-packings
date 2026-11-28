module

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17470Data

/-! # Gram checks for row 17470 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


private def box17470_7_start : Option (Grid 11) :=
  some (angleStart row17470Pattern row17470Cuts (197226789392319, 197656654458315))

def box17470_7_gram0 : Tree 11 := .split 18 0x612051a4a17251729062a05221702130a675a27597658765926560729762956270625062 3 5 (-106539105455311) (.split 2 0x93725083 0 5 (91699294845792) (.close 16 0xa19491729761615051966195a96591a46172a98095809065a052605295806150) (.close 29 0x9130931093a891a490629271a9419031a980917693729762906292719031972191a4a9809031612091a4a1726172a98021709065706590626052)) (.split 12 0x903191a4a9809031936591a4a083a98053a8a87563758753 0 5 (101721353693646) (.close 16 0xa194a98391729761615093106195906591a45193a95391506130936560529580) (.close 9 0xa194a9839172978021709310706590626052))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 32000 in
private theorem box17470_7_gram0_checked : box17470_7_gram0.checkToFrom row17470Orientation.signs (fun _ => false) box17470_7_start = true := by
  decide +kernel

def box17470_7 : CoherenceTree 11 := .box box17470_7_gram0

theorem box17470_7_checked : box17470_7.withAngles row17470Pattern row17470Orientation.signs row17470Cuts
    (fun _ _ => false) (197226789392319, 197656654458315) = true := box17470_7_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
