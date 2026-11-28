module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29713Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29713Box10.Bounds

/-! # Gram checks for row 29713 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box29713_10_gram2_run : box29713_10_gram1_left.bind (run row29713Orientation.signs 0 0x0) = box29713_10_gram1_left :=
  run_from_zero row29713Orientation.signs 0 box29713_10_gram1_left

private def box29713_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_10_gram1_left 0 0 1 10 (72108931745805) false).map Grid.toRows)
private def box29713_10_gram2_left : Option (Grid 12) := box29713_10_gram2_leftRows.map Grid.ofRows
private theorem box29713_10_gram2_left_eq : splitChild? row29713Orientation.signs box29713_10_gram1_left 0 0 1 10 (72108931745805) false = box29713_10_gram2_left := by decide +kernel

private def box29713_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_10_gram1_left 0 0 1 10 (72108931745805) true).map Grid.toRows)
private def box29713_10_gram2_right : Option (Grid 12) := box29713_10_gram2_rightRows.map Grid.ofRows
private theorem box29713_10_gram2_right_eq : splitChild? row29713Orientation.signs box29713_10_gram1_left 0 0 1 10 (72108931745805) true = box29713_10_gram2_right := by decide +kernel

private def box29713_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_10_gram2_left.bind (run row29713Orientation.signs 32 0x918686b561b5b685b185618585b481a4a874b854b891b451b4a0a47096bab1a9b0a985a6b6a581a4a093708287a1b0a180a140a1a891b091a451a541a931a031903171a091a3a193a9b190a1))).map Grid.toRows)
private def box29713_10_gram3_run0 : Option (Grid 12) := box29713_10_gram3_run0Rows.map Grid.ofRows
private theorem box29713_10_gram3_run0_eq : (box29713_10_gram2_left.bind (run row29713Orientation.signs 32 0x918686b561b5b685b185618585b481a4a874b854b891b451b4a0a47096bab1a9b0a985a6b6a581a4a093708287a1b0a180a140a1a891b091a451a541a931a031903171a091a3a193a9b190a1)) = box29713_10_gram3_run0 := by decide +kernel

private def box29713_10_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_10_gram3_run0.bind (run row29713Orientation.signs 6 0x918686b561b5b685b1856185))).map Grid.toRows)
private def box29713_10_gram3_run32 : Option (Grid 12) := box29713_10_gram3_run32Rows.map Grid.ofRows
private theorem box29713_10_gram3_run32_eq : (box29713_10_gram3_run0.bind (run row29713Orientation.signs 6 0x918686b561b5b685b1856185)) = box29713_10_gram3_run32 := by decide +kernel

private theorem box29713_10_gram3_run : box29713_10_gram2_left.bind (run row29713Orientation.signs 38 0x918686b561b5b685b185618585b481a4a874b854b891b451b4a0a47096bab1a9b0a985a6b6a581a4a093708287a1b0a180a140a1a891b091a451a541a931a031903171a091a3a193a9b190a1) = box29713_10_gram3_run32 :=
  run_from_eq row29713Orientation.signs 32 6 0x918686b561b5b685b185618585b481a4a874b854b891b451b4a0a47096bab1a9b0a985a6b6a581a4a093708287a1b0a180a140a1a891b091a451a541a931a031903171a091a3a193a9b190a1 box29713_10_gram3_run0_eq (box29713_10_gram3_run32_eq)

def box29713_10_gram3 : Tree 12 := .close 38 0x918686b561b5b685b185618585b481a4a874b854b891b451b4a0a47096bab1a9b0a985a6b6a581a4a093708287a1b0a180a140a1a891b091a451a541a931a031903171a091a3a193a9b190a1
private theorem box29713_10_gram3_checked : box29713_10_gram3.checkToFrom row29713Orientation.signs (fun _ => false) box29713_10_gram2_left = true :=
  Tree.checkToFrom_close_eq box29713_10_gram3_run (by decide +kernel)

private theorem box29713_10_gram4_run : box29713_10_gram2_right.bind (run row29713Orientation.signs 0 0x0) = box29713_10_gram2_right :=
  run_from_zero row29713Orientation.signs 0 box29713_10_gram2_right

private def box29713_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_10_gram2_right 0 0 1 10 (93864307418536) false).map Grid.toRows)
private def box29713_10_gram4_left : Option (Grid 12) := box29713_10_gram4_leftRows.map Grid.ofRows
private theorem box29713_10_gram4_left_eq : splitChild? row29713Orientation.signs box29713_10_gram2_right 0 0 1 10 (93864307418536) false = box29713_10_gram4_left := by decide +kernel

private def box29713_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_10_gram2_right 0 0 1 10 (93864307418536) true).map Grid.toRows)
private def box29713_10_gram4_right : Option (Grid 12) := box29713_10_gram4_rightRows.map Grid.ofRows
private theorem box29713_10_gram4_right_eq : splitChild? row29713Orientation.signs box29713_10_gram2_right 0 0 1 10 (93864307418536) true = box29713_10_gram4_right := by decide +kernel

private def box29713_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_10_gram4_left.bind (run row29713Orientation.signs 21 0x8396a8b187b1b0a1b07590a196815041a93171a096bab3a9b6a561a591a3a9b140a1a451a541a931a031))).map Grid.toRows)
private def box29713_10_gram5_run0 : Option (Grid 12) := box29713_10_gram5_run0Rows.map Grid.ofRows
private theorem box29713_10_gram5_run0_eq : (box29713_10_gram4_left.bind (run row29713Orientation.signs 21 0x8396a8b187b1b0a1b07590a196815041a93171a096bab3a9b6a561a591a3a9b140a1a451a541a931a031)) = box29713_10_gram5_run0 := by decide +kernel

private theorem box29713_10_gram5_run : box29713_10_gram4_left.bind (run row29713Orientation.signs 21 0x8396a8b187b1b0a1b07590a196815041a93171a096bab3a9b6a561a591a3a9b140a1a451a541a931a031) = box29713_10_gram5_run0 :=
  box29713_10_gram5_run0_eq

private def box29713_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_10_gram5_run0 0 0 5 10 (-112912096697876) false).map Grid.toRows)
private def box29713_10_gram5_left : Option (Grid 12) := box29713_10_gram5_leftRows.map Grid.ofRows
private theorem box29713_10_gram5_left_eq : splitChild? row29713Orientation.signs box29713_10_gram5_run0 0 0 5 10 (-112912096697876) false = box29713_10_gram5_left := by decide +kernel

private def box29713_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_10_gram5_run0 0 0 5 10 (-112912096697876) true).map Grid.toRows)
private def box29713_10_gram5_right : Option (Grid 12) := box29713_10_gram5_rightRows.map Grid.ofRows
private theorem box29713_10_gram5_right_eq : splitChild? row29713Orientation.signs box29713_10_gram5_run0 0 0 5 10 (-112912096697876) true = box29713_10_gram5_right := by decide +kernel

private def box29713_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_10_gram5_left.bind (run row29713Orientation.signs 11 0xa851a841854181b685a6b186b6a561a581a4a874a451))).map Grid.toRows)
private def box29713_10_gram6_run0 : Option (Grid 12) := box29713_10_gram6_run0Rows.map Grid.ofRows
private theorem box29713_10_gram6_run0_eq : (box29713_10_gram5_left.bind (run row29713Orientation.signs 11 0xa851a841854181b685a6b186b6a561a581a4a874a451)) = box29713_10_gram6_run0 := by decide +kernel

private theorem box29713_10_gram6_run : box29713_10_gram5_left.bind (run row29713Orientation.signs 11 0xa851a841854181b685a6b186b6a561a581a4a874a451) = box29713_10_gram6_run0 :=
  box29713_10_gram6_run0_eq

def box29713_10_gram6 : Tree 12 := .close 11 0xa851a841854181b685a6b186b6a561a581a4a874a451
private theorem box29713_10_gram6_checked : box29713_10_gram6.checkToFrom row29713Orientation.signs (fun _ => false) box29713_10_gram5_left = true :=
  Tree.checkToFrom_close_eq box29713_10_gram6_run (by decide +kernel)

private def box29713_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_10_gram5_right.bind (run row29713Orientation.signs 32 0xb0938563706243a140a163ba60bab386438664b5b365a874b093a8b187b1b8615341b4a071a0a47063ba8396b386438664b5b3656194b093706294a143a140a1b8615341b4a0a47063ba60ba83969486b386438664b5b3656194b093706294a143a140a1b8615341b4a0a47063ba60ba83969486b386438664b5b365b0936183706243a140a1b861b4a0a47063ba60ba8396b386b365b09361837062b86163ba8396b38676a5b365618376a063ba60ba8396b093b365b3a19681b86196ba63ba61b8b38676b5b6a5b4a5b3a561a5))).map Grid.toRows)
private def box29713_10_gram7_run0 : Option (Grid 12) := box29713_10_gram7_run0Rows.map Grid.ofRows
private theorem box29713_10_gram7_run0_eq : (box29713_10_gram5_right.bind (run row29713Orientation.signs 32 0xb0938563706243a140a163ba60bab386438664b5b365a874b093a8b187b1b8615341b4a071a0a47063ba8396b386438664b5b3656194b093706294a143a140a1b8615341b4a0a47063ba60ba83969486b386438664b5b3656194b093706294a143a140a1b8615341b4a0a47063ba60ba83969486b386438664b5b365b0936183706243a140a1b861b4a0a47063ba60ba8396b386b365b09361837062b86163ba8396b38676a5b365618376a063ba60ba8396b093b365b3a19681b86196ba63ba61b8b38676b5b6a5b4a5b3a561a5)) = box29713_10_gram7_run0 := by decide +kernel

private def box29713_10_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_10_gram7_run0.bind (run row29713Orientation.signs 32 0xb0938563706243a140a163ba60bab386438664b5b365a874b093a8b187b1b8615341b4a071a0a47063ba8396b386438664b5b3656194b093706294a143a140a1b8615341b4a0a47063ba60ba83969486b386438664b5b3656194b093706294a143a140a1b8615341b4a0a47063ba60ba83969486b386438664b5b365b0936183706243a140a1b861b4a0a47063ba))).map Grid.toRows)
private def box29713_10_gram7_run32 : Option (Grid 12) := box29713_10_gram7_run32Rows.map Grid.ofRows
private theorem box29713_10_gram7_run32_eq : (box29713_10_gram7_run0.bind (run row29713Orientation.signs 32 0xb0938563706243a140a163ba60bab386438664b5b365a874b093a8b187b1b8615341b4a071a0a47063ba8396b386438664b5b3656194b093706294a143a140a1b8615341b4a0a47063ba60ba83969486b386438664b5b3656194b093706294a143a140a1b8615341b4a0a47063ba60ba83969486b386438664b5b365b0936183706243a140a1b861b4a0a47063ba)) = box29713_10_gram7_run32 := by decide +kernel

private def box29713_10_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_10_gram7_run32.bind (run row29713Orientation.signs 32 0xb0938563706243a140a163ba60bab386438664b5b365a874b093a8b187b1b8615341b4a071a0a47063ba8396b386438664b5b3656194b093706294a143a140a1b8615341b4a0a47063ba60ba8396))).map Grid.toRows)
private def box29713_10_gram7_run64 : Option (Grid 12) := box29713_10_gram7_run64Rows.map Grid.ofRows
private theorem box29713_10_gram7_run64_eq : (box29713_10_gram7_run32.bind (run row29713Orientation.signs 32 0xb0938563706243a140a163ba60bab386438664b5b365a874b093a8b187b1b8615341b4a071a0a47063ba8396b386438664b5b3656194b093706294a143a140a1b8615341b4a0a47063ba60ba8396)) = box29713_10_gram7_run64 := by decide +kernel

private def box29713_10_gram7_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_10_gram7_run64.bind (run row29713Orientation.signs 7 0xb0938563706243a140a163ba60ba))).map Grid.toRows)
private def box29713_10_gram7_run96 : Option (Grid 12) := box29713_10_gram7_run96Rows.map Grid.ofRows
private theorem box29713_10_gram7_run96_eq : (box29713_10_gram7_run64.bind (run row29713Orientation.signs 7 0xb0938563706243a140a163ba60ba)) = box29713_10_gram7_run96 := by decide +kernel

private theorem box29713_10_gram7_run : box29713_10_gram5_right.bind (run row29713Orientation.signs 103 0xb0938563706243a140a163ba60bab386438664b5b365a874b093a8b187b1b8615341b4a071a0a47063ba8396b386438664b5b3656194b093706294a143a140a1b8615341b4a0a47063ba60ba83969486b386438664b5b3656194b093706294a143a140a1b8615341b4a0a47063ba60ba83969486b386438664b5b365b0936183706243a140a1b861b4a0a47063ba60ba8396b386b365b09361837062b86163ba8396b38676a5b365618376a063ba60ba8396b093b365b3a19681b86196ba63ba61b8b38676b5b6a5b4a5b3a561a5) = box29713_10_gram7_run96 :=
  run_from_eq row29713Orientation.signs 32 71 0xb0938563706243a140a163ba60bab386438664b5b365a874b093a8b187b1b8615341b4a071a0a47063ba8396b386438664b5b3656194b093706294a143a140a1b8615341b4a0a47063ba60ba83969486b386438664b5b3656194b093706294a143a140a1b8615341b4a0a47063ba60ba83969486b386438664b5b365b0936183706243a140a1b861b4a0a47063ba60ba8396b386b365b09361837062b86163ba8396b38676a5b365618376a063ba60ba8396b093b365b3a19681b86196ba63ba61b8b38676b5b6a5b4a5b3a561a5 box29713_10_gram7_run0_eq (run_from_eq row29713Orientation.signs 32 39 0xb0938563706243a140a163ba60bab386438664b5b365a874b093a8b187b1b8615341b4a071a0a47063ba8396b386438664b5b3656194b093706294a143a140a1b8615341b4a0a47063ba60ba83969486b386438664b5b3656194b093706294a143a140a1b8615341b4a0a47063ba60ba83969486b386438664b5b365b0936183706243a140a1b861b4a0a47063ba box29713_10_gram7_run32_eq (run_from_eq row29713Orientation.signs 32 7 0xb0938563706243a140a163ba60bab386438664b5b365a874b093a8b187b1b8615341b4a071a0a47063ba8396b386438664b5b3656194b093706294a143a140a1b8615341b4a0a47063ba60ba8396 box29713_10_gram7_run64_eq (box29713_10_gram7_run96_eq)))

private def box29713_10_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_10_gram7_run96 0 0 1 10 (82986619582170) false).map Grid.toRows)
private def box29713_10_gram7_left : Option (Grid 12) := box29713_10_gram7_leftRows.map Grid.ofRows
private theorem box29713_10_gram7_left_eq : splitChild? row29713Orientation.signs box29713_10_gram7_run96 0 0 1 10 (82986619582170) false = box29713_10_gram7_left := by decide +kernel

private def box29713_10_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29713Orientation.signs box29713_10_gram7_run96 0 0 1 10 (82986619582170) true).map Grid.toRows)
private def box29713_10_gram7_right : Option (Grid 12) := box29713_10_gram7_rightRows.map Grid.ofRows
private theorem box29713_10_gram7_right_eq : splitChild? row29713Orientation.signs box29713_10_gram7_run96 0 0 1 10 (82986619582170) true = box29713_10_gram7_right := by decide +kernel

private def box29713_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_10_gram7_left.bind (run row29713Orientation.signs 32 0x918696b586b56195b8658594968495848154856364538543867287a194a153a143a1b8915341a931a470764095ba63ba60ba8396948664b5b1a5b0a5b36581a4a87491a3b0937082a9b1a8b187a1b3a143a180a150a140a1a4515341a931a031b4a071a0a470))).map Grid.toRows)
private def box29713_10_gram8_run0 : Option (Grid 12) := box29713_10_gram8_run0Rows.map Grid.ofRows
private theorem box29713_10_gram8_run0_eq : (box29713_10_gram7_left.bind (run row29713Orientation.signs 32 0x918696b586b56195b8658594968495848154856364538543867287a194a153a143a1b8915341a931a470764095ba63ba60ba8396948664b5b1a5b0a5b36581a4a87491a3b0937082a9b1a8b187a1b3a143a180a150a140a1a4515341a931a031b4a071a0a470)) = box29713_10_gram8_run0 := by decide +kernel

private def box29713_10_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_10_gram8_run0.bind (run row29713Orientation.signs 19 0x918696b586b56195b8658594968495848154856364538543867287a194a153a143a1b8915341))).map Grid.toRows)
private def box29713_10_gram8_run32 : Option (Grid 12) := box29713_10_gram8_run32Rows.map Grid.ofRows
private theorem box29713_10_gram8_run32_eq : (box29713_10_gram8_run0.bind (run row29713Orientation.signs 19 0x918696b586b56195b8658594968495848154856364538543867287a194a153a143a1b8915341)) = box29713_10_gram8_run32 := by decide +kernel

private theorem box29713_10_gram8_run : box29713_10_gram7_left.bind (run row29713Orientation.signs 51 0x918696b586b56195b8658594968495848154856364538543867287a194a153a143a1b8915341a931a470764095ba63ba60ba8396948664b5b1a5b0a5b36581a4a87491a3b0937082a9b1a8b187a1b3a143a180a150a140a1a4515341a931a031b4a071a0a470) = box29713_10_gram8_run32 :=
  run_from_eq row29713Orientation.signs 32 19 0x918696b586b56195b8658594968495848154856364538543867287a194a153a143a1b8915341a931a470764095ba63ba60ba8396948664b5b1a5b0a5b36581a4a87491a3b0937082a9b1a8b187a1b3a143a180a150a140a1a4515341a931a031b4a071a0a470 box29713_10_gram8_run0_eq (box29713_10_gram8_run32_eq)

def box29713_10_gram8 : Tree 12 := .close 51 0x918696b586b56195b8658594968495848154856364538543867287a194a153a143a1b8915341a931a470764095ba63ba60ba8396948664b5b1a5b0a5b36581a4a87491a3b0937082a9b1a8b187a1b3a143a180a150a140a1a4515341a931a031b4a071a0a470
private theorem box29713_10_gram8_checked : box29713_10_gram8.checkToFrom row29713Orientation.signs (fun _ => false) box29713_10_gram7_left = true :=
  Tree.checkToFrom_close_eq box29713_10_gram8_run (by decide +kernel)

private def box29713_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_10_gram7_right.bind (run row29713Orientation.signs 15 0x806280328396328686b5b86580a4a8648364a843854343a140a1a451a031))).map Grid.toRows)
private def box29713_10_gram9_run0 : Option (Grid 12) := box29713_10_gram9_run0Rows.map Grid.ofRows
private theorem box29713_10_gram9_run0_eq : (box29713_10_gram7_right.bind (run row29713Orientation.signs 15 0x806280328396328686b5b86580a4a8648364a843854343a140a1a451a031)) = box29713_10_gram9_run0 := by decide +kernel

private theorem box29713_10_gram9_run : box29713_10_gram7_right.bind (run row29713Orientation.signs 15 0x806280328396328686b5b86580a4a8648364a843854343a140a1a451a031) = box29713_10_gram9_run0 :=
  box29713_10_gram9_run0_eq

def box29713_10_gram9 : Tree 12 := .close 15 0x806280328396328686b5b86580a4a8648364a843854343a140a1a451a031
private theorem box29713_10_gram9_checked : box29713_10_gram9.checkToFrom row29713Orientation.signs (fun _ => false) box29713_10_gram7_right = true :=
  Tree.checkToFrom_close_eq box29713_10_gram9_run (by decide +kernel)

def box29713_10_gram7 : Tree 12 := .split 103 0xb0938563706243a140a163ba60bab386438664b5b365a874b093a8b187b1b8615341b4a071a0a47063ba8396b386438664b5b3656194b093706294a143a140a1b8615341b4a0a47063ba60ba83969486b386438664b5b3656194b093706294a143a140a1b8615341b4a0a47063ba60ba83969486b386438664b5b365b0936183706243a140a1b861b4a0a47063ba60ba8396b386b365b09361837062b86163ba8396b38676a5b365618376a063ba60ba8396b093b365b3a19681b86196ba63ba61b8b38676b5b6a5b4a5b3a561a5 1 10 (82986619582170) box29713_10_gram8 box29713_10_gram9
private theorem box29713_10_gram7_checked : box29713_10_gram7.checkToFrom row29713Orientation.signs (fun _ => false) box29713_10_gram5_right = true :=
  Tree.checkToFrom_split_eq box29713_10_gram7_run box29713_10_gram7_left_eq box29713_10_gram7_right_eq box29713_10_gram8_checked box29713_10_gram9_checked

def box29713_10_gram5 : Tree 12 := .split 21 0x8396a8b187b1b0a1b07590a196815041a93171a096bab3a9b6a561a591a3a9b140a1a451a541a931a031 5 10 (-112912096697876) box29713_10_gram6 box29713_10_gram7
private theorem box29713_10_gram5_checked : box29713_10_gram5.checkToFrom row29713Orientation.signs (fun _ => false) box29713_10_gram4_left = true :=
  Tree.checkToFrom_split_eq box29713_10_gram5_run box29713_10_gram5_left_eq box29713_10_gram5_right_eq box29713_10_gram6_checked box29713_10_gram7_checked

private def box29713_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29713_10_gram4_right.bind (run row29713Orientation.signs 18 0x61b96198b1869186817487b196b1b891968171a096bab186b6a571a561a5a9b1a541a031))).map Grid.toRows)
private def box29713_10_gram10_run0 : Option (Grid 12) := box29713_10_gram10_run0Rows.map Grid.ofRows
private theorem box29713_10_gram10_run0_eq : (box29713_10_gram4_right.bind (run row29713Orientation.signs 18 0x61b96198b1869186817487b196b1b891968171a096bab186b6a571a561a5a9b1a541a031)) = box29713_10_gram10_run0 := by decide +kernel

private theorem box29713_10_gram10_run : box29713_10_gram4_right.bind (run row29713Orientation.signs 18 0x61b96198b1869186817487b196b1b891968171a096bab186b6a571a561a5a9b1a541a031) = box29713_10_gram10_run0 :=
  box29713_10_gram10_run0_eq

def box29713_10_gram10 : Tree 12 := .close 18 0x61b96198b1869186817487b196b1b891968171a096bab186b6a571a561a5a9b1a541a031
private theorem box29713_10_gram10_checked : box29713_10_gram10.checkToFrom row29713Orientation.signs (fun _ => false) box29713_10_gram4_right = true :=
  Tree.checkToFrom_close_eq box29713_10_gram10_run (by decide +kernel)

def box29713_10_gram4 : Tree 12 := .split 0 0x0 1 10 (93864307418536) box29713_10_gram5 box29713_10_gram10
private theorem box29713_10_gram4_checked : box29713_10_gram4.checkToFrom row29713Orientation.signs (fun _ => false) box29713_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box29713_10_gram4_run box29713_10_gram4_left_eq box29713_10_gram4_right_eq box29713_10_gram5_checked box29713_10_gram10_checked

def box29713_10_gram2 : Tree 12 := .split 0 0x0 1 10 (72108931745805) box29713_10_gram3 box29713_10_gram4
theorem box29713_10_gram2_checked : box29713_10_gram2.checkToFrom row29713Orientation.signs (fun _ => false) box29713_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box29713_10_gram2_run box29713_10_gram2_left_eq box29713_10_gram2_right_eq box29713_10_gram3_checked box29713_10_gram4_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
