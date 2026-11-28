module

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17470Data

/-! # Gram checks for row 17470 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


private def box17470_9_start : Option (Grid 11) :=
  some (angleStart row17470Pattern row17470Cuts (198086519524310, 198516384590305))

def box17470_9_gram0 : Tree 11 := .split 13 0xa1726172517290622170a675a275876592656072976295627062 3 5 (-105613252239537) (.split 3 0x51a463723275 0 5 (100143260103296) (.close 5 0xa194a965916595806150) (.close 14 0x2196619591a4a194a17291627132a9802170613070659062a0526052)) (.close 21 0x31202196619591a4a1949172976292719780a96591a4a9538753a653613053a89376a875637532758753)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 32000 in
private theorem box17470_9_gram0_checked : box17470_9_gram0.checkToFrom row17470Orientation.signs (fun _ => false) box17470_9_start = true := by
  decide +kernel

def box17470_9 : CoherenceTree 11 := .box box17470_9_gram0

theorem box17470_9_checked : box17470_9.withAngles row17470Pattern row17470Orientation.signs row17470Cuts
    (fun _ _ => false) (198086519524310, 198516384590305) = true := box17470_9_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
