module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30336Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30336Box13.Bounds

/-! # Gram checks for row 30336 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30336_13_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_13_gram6_right.bind (run row30336Orientation.signs 7 0x76a8a19898a787a6a694a6876487))).map Grid.toRows)
private def box30336_13_gram42_run0 : Option (Grid 12) := box30336_13_gram42_run0Rows.map Grid.ofRows
private theorem box30336_13_gram42_run0_eq : (box30336_13_gram6_right.bind (run row30336Orientation.signs 7 0x76a8a19898a787a6a694a6876487)) = box30336_13_gram42_run0 := by decide +kernel

private theorem box30336_13_gram42_run : box30336_13_gram6_right.bind (run row30336Orientation.signs 7 0x76a8a19898a787a6a694a6876487) = box30336_13_gram42_run0 :=
  box30336_13_gram42_run0_eq

private def box30336_13_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_13_gram42_run0 0 0 4 7 (-71446237879839) false).map Grid.toRows)
private def box30336_13_gram42_left : Option (Grid 12) := box30336_13_gram42_leftRows.map Grid.ofRows
private theorem box30336_13_gram42_left_eq : splitChild? row30336Orientation.signs box30336_13_gram42_run0 0 0 4 7 (-71446237879839) false = box30336_13_gram42_left := by decide +kernel

private def box30336_13_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_13_gram42_run0 0 0 4 7 (-71446237879839) true).map Grid.toRows)
private def box30336_13_gram42_right : Option (Grid 12) := box30336_13_gram42_rightRows.map Grid.ofRows
private theorem box30336_13_gram42_right_eq : splitChild? row30336Orientation.signs box30336_13_gram42_run0 0 0 4 7 (-71446237879839) true = box30336_13_gram42_right := by decide +kernel

private def box30336_13_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_13_gram42_left.bind (run row30336Orientation.signs 32 0x21a5a1742174716374826172213031203287a2864286217672838273321063a831b7217671a46184728332107486217672a8819498748273321076a831b7a876a376217671a472a874868273321076a831b7a876217671a476a863a872a872a67486a876618476a8b38787a682a6a876a694a194819461946174a9649864a197648771b471a4))).map Grid.toRows)
private def box30336_13_gram43_run0 : Option (Grid 12) := box30336_13_gram43_run0Rows.map Grid.ofRows
private theorem box30336_13_gram43_run0_eq : (box30336_13_gram42_left.bind (run row30336Orientation.signs 32 0x21a5a1742174716374826172213031203287a2864286217672838273321063a831b7217671a46184728332107486217672a8819498748273321076a831b7a876a376217671a472a874868273321076a831b7a876217671a476a863a872a872a67486a876618476a8b38787a682a6a876a694a194819461946174a9649864a197648771b471a4)) = box30336_13_gram43_run0 := by decide +kernel

private def box30336_13_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_13_gram43_run0.bind (run row30336Orientation.signs 32 0x21a5a1742174716374826172213031203287a2864286217672838273321063a831b7217671a46184728332107486217672a8819498748273321076a831b7a876a376217671a4))).map Grid.toRows)
private def box30336_13_gram43_run32 : Option (Grid 12) := box30336_13_gram43_run32Rows.map Grid.ofRows
private theorem box30336_13_gram43_run32_eq : (box30336_13_gram43_run0.bind (run row30336Orientation.signs 32 0x21a5a1742174716374826172213031203287a2864286217672838273321063a831b7217671a46184728332107486217672a8819498748273321076a831b7a876a376217671a4)) = box30336_13_gram43_run32 := by decide +kernel

private def box30336_13_gram43_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_13_gram43_run32.bind (run row30336Orientation.signs 3 0x21a5a1742174))).map Grid.toRows)
private def box30336_13_gram43_run64 : Option (Grid 12) := box30336_13_gram43_run64Rows.map Grid.ofRows
private theorem box30336_13_gram43_run64_eq : (box30336_13_gram43_run32.bind (run row30336Orientation.signs 3 0x21a5a1742174)) = box30336_13_gram43_run64 := by decide +kernel

private theorem box30336_13_gram43_run : box30336_13_gram42_left.bind (run row30336Orientation.signs 67 0x21a5a1742174716374826172213031203287a2864286217672838273321063a831b7217671a46184728332107486217672a8819498748273321076a831b7a876a376217671a472a874868273321076a831b7a876217671a476a863a872a872a67486a876618476a8b38787a682a6a876a694a194819461946174a9649864a197648771b471a4) = box30336_13_gram43_run64 :=
  run_from_eq row30336Orientation.signs 32 35 0x21a5a1742174716374826172213031203287a2864286217672838273321063a831b7217671a46184728332107486217672a8819498748273321076a831b7a876a376217671a472a874868273321076a831b7a876217671a476a863a872a872a67486a876618476a8b38787a682a6a876a694a194819461946174a9649864a197648771b471a4 box30336_13_gram43_run0_eq (run_from_eq row30336Orientation.signs 32 3 0x21a5a1742174716374826172213031203287a2864286217672838273321063a831b7217671a46184728332107486217672a8819498748273321076a831b7a876a376217671a4 box30336_13_gram43_run32_eq (box30336_13_gram43_run64_eq))

def box30336_13_gram43 : Tree 12 := .close 67 0x21a5a1742174716374826172213031203287a2864286217672838273321063a831b7217671a46184728332107486217672a8819498748273321076a831b7a876a376217671a472a874868273321076a831b7a876217671a476a863a872a872a67486a876618476a8b38787a682a6a876a694a194819461946174a9649864a197648771b471a4
private theorem box30336_13_gram43_checked : box30336_13_gram43.checkToFrom row30336Orientation.signs (fun _ => false) box30336_13_gram42_left = true :=
  Tree.checkToFrom_close_eq box30336_13_gram43_run (by decide +kernel)

private def box30336_13_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_13_gram42_right.bind (run row30336Orientation.signs 4 0x74a9a97474a9a974))).map Grid.toRows)
private def box30336_13_gram44_run0 : Option (Grid 12) := box30336_13_gram44_run0Rows.map Grid.ofRows
private theorem box30336_13_gram44_run0_eq : (box30336_13_gram42_right.bind (run row30336Orientation.signs 4 0x74a9a97474a9a974)) = box30336_13_gram44_run0 := by decide +kernel

private theorem box30336_13_gram44_run : box30336_13_gram42_right.bind (run row30336Orientation.signs 4 0x74a9a97474a9a974) = box30336_13_gram44_run0 :=
  box30336_13_gram44_run0_eq

def box30336_13_gram44 : Tree 12 := .close 4 0x74a9a97474a9a974
private theorem box30336_13_gram44_checked : box30336_13_gram44.checkToFrom row30336Orientation.signs (fun _ => false) box30336_13_gram42_right = true :=
  Tree.checkToFrom_close_eq box30336_13_gram44_run (by decide +kernel)

def box30336_13_gram42 : Tree 12 := .split 7 0x76a8a19898a787a6a694a6876487 4 7 (-71446237879839) box30336_13_gram43 box30336_13_gram44
theorem box30336_13_gram42_checked : box30336_13_gram42.checkToFrom row30336Orientation.signs (fun _ => false) box30336_13_gram6_right = true :=
  Tree.checkToFrom_split_eq box30336_13_gram42_run box30336_13_gram42_left_eq box30336_13_gram42_right_eq box30336_13_gram43_checked box30336_13_gram44_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
