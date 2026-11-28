module

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17470Data

/-! # Gram checks for row 17470 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


private def box17470_8_start : Option (Grid 11) :=
  some (angleStart row17470Pattern row17470Cuts (197656654458315, 198086519524310))

def box17470_8_gram0 : Tree 11 := .split 16 0xa172617251729062a0522170a675a27597658765926560725072976295627062 3 5 (-104427740820096) (.split 2 0x93723275 0 5 (96779510454815) (.close 11 0x2196619591a46150a96551a4a9809065a05260529580) (.close 23 0x93109176619591a4a1949572937291629062927190319721612091a4a17291627132a98021706130706590626052)) (.close 23 0x2196619591a4a194a9839172976292719780931091a49031a98091a4a0838753a980613053a89376a87563758753)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 32000 in
private theorem box17470_8_gram0_checked : box17470_8_gram0.checkToFrom row17470Orientation.signs (fun _ => false) box17470_8_start = true := by
  decide +kernel

def box17470_8 : CoherenceTree 11 := .box box17470_8_gram0

theorem box17470_8_checked : box17470_8.withAngles row17470Pattern row17470Orientation.signs row17470Cuts
    (fun _ _ => false) (197656654458315, 198086519524310) = true := box17470_8_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
