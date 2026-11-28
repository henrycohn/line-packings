module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

/-! # Gram checks for row 27686 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_28_gram1756_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1744_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_28_gram1756_run0 : Option (Grid 12) := box27686_28_gram1756_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1756_run0_eq : (box27686_28_gram1744_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_28_gram1756_run0 := by decide +kernel

private theorem box27686_28_gram1756_run : box27686_28_gram1744_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_28_gram1756_run0 :=
  box27686_28_gram1756_run0_eq

private def box27686_28_gram1756_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1756_run0 0 0 3 7 (97407459372753) false).map Grid.toRows)
private def box27686_28_gram1756_left : Option (Grid 12) := box27686_28_gram1756_leftRows.map Grid.ofRows
private theorem box27686_28_gram1756_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1756_run0 0 0 3 7 (97407459372753) false = box27686_28_gram1756_left := by decide +kernel

private def box27686_28_gram1756_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1756_run0 0 0 3 7 (97407459372753) true).map Grid.toRows)
private def box27686_28_gram1756_right : Option (Grid 12) := box27686_28_gram1756_rightRows.map Grid.ofRows
private theorem box27686_28_gram1756_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1756_run0 0 0 3 7 (97407459372753) true = box27686_28_gram1756_right := by decide +kernel

private def box27686_28_gram1757_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1756_left.bind (run row27686Orientation.signs 7 0x6372217376536372327053717031))).map Grid.toRows)
private def box27686_28_gram1757_run0 : Option (Grid 12) := box27686_28_gram1757_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1757_run0_eq : (box27686_28_gram1756_left.bind (run row27686Orientation.signs 7 0x6372217376536372327053717031)) = box27686_28_gram1757_run0 := by decide +kernel

private theorem box27686_28_gram1757_run : box27686_28_gram1756_left.bind (run row27686Orientation.signs 7 0x6372217376536372327053717031) = box27686_28_gram1757_run0 :=
  box27686_28_gram1757_run0_eq

private def box27686_28_gram1757_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1757_run0 0 0 1 10 (90779292159760) false).map Grid.toRows)
private def box27686_28_gram1757_left : Option (Grid 12) := box27686_28_gram1757_leftRows.map Grid.ofRows
private theorem box27686_28_gram1757_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1757_run0 0 0 1 10 (90779292159760) false = box27686_28_gram1757_left := by decide +kernel

private def box27686_28_gram1757_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1757_run0 0 0 1 10 (90779292159760) true).map Grid.toRows)
private def box27686_28_gram1757_right : Option (Grid 12) := box27686_28_gram1757_rightRows.map Grid.ofRows
private theorem box27686_28_gram1757_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1757_run0 0 0 1 10 (90779292159760) true = box27686_28_gram1757_right := by decide +kernel

private def box27686_28_gram1758_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1757_left.bind (run row27686Orientation.signs 32 0x70627681608186b996b898b66175967186717621983096b861759783807387a1867176216175817387a17621983061758173807387a1762161a561758173a65376539143635287a1537143a75273817387a175a1a471a371))).map Grid.toRows)
private def box27686_28_gram1758_run0 : Option (Grid 12) := box27686_28_gram1758_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1758_run0_eq : (box27686_28_gram1757_left.bind (run row27686Orientation.signs 32 0x70627681608186b996b898b66175967186717621983096b861759783807387a1867176216175817387a17621983061758173807387a1762161a561758173a65376539143635287a1537143a75273817387a175a1a471a371)) = box27686_28_gram1758_run0 := by decide +kernel

private def box27686_28_gram1758_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1758_run0.bind (run row27686Orientation.signs 12 0x70627681608186b996b898b66175967186717621983096b8))).map Grid.toRows)
private def box27686_28_gram1758_run32 : Option (Grid 12) := box27686_28_gram1758_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1758_run32_eq : (box27686_28_gram1758_run0.bind (run row27686Orientation.signs 12 0x70627681608186b996b898b66175967186717621983096b8)) = box27686_28_gram1758_run32 := by decide +kernel

private theorem box27686_28_gram1758_run : box27686_28_gram1757_left.bind (run row27686Orientation.signs 44 0x70627681608186b996b898b66175967186717621983096b861759783807387a1867176216175817387a17621983061758173807387a1762161a561758173a65376539143635287a1537143a75273817387a175a1a471a371) = box27686_28_gram1758_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x70627681608186b996b898b66175967186717621983096b861759783807387a1867176216175817387a17621983061758173807387a1762161a561758173a65376539143635287a1537143a75273817387a175a1a471a371 box27686_28_gram1758_run0_eq (box27686_28_gram1758_run32_eq)

def box27686_28_gram1758 : Tree 12 := .close 44 0x70627681608186b996b898b66175967186717621983096b861759783807387a1867176216175817387a17621983061758173807387a1762161a561758173a65376539143635287a1537143a75273817387a175a1a471a371
private theorem box27686_28_gram1758_checked : box27686_28_gram1758.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1757_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1758_run (by decide +kernel)

private def box27686_28_gram1759_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1757_right.bind (run row27686Orientation.signs 32 0x86b996b898b696718671762186b996b898b661759783967186717621983096b861758173807387a186717621617597837621983061a581738073a65376539143635287a1537143a75273817387a175a1a471a371))).map Grid.toRows)
private def box27686_28_gram1759_run0 : Option (Grid 12) := box27686_28_gram1759_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1759_run0_eq : (box27686_28_gram1757_right.bind (run row27686Orientation.signs 32 0x86b996b898b696718671762186b996b898b661759783967186717621983096b861758173807387a186717621617597837621983061a581738073a65376539143635287a1537143a75273817387a175a1a471a371)) = box27686_28_gram1759_run0 := by decide +kernel

private def box27686_28_gram1759_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1759_run0.bind (run row27686Orientation.signs 10 0x86b996b898b696718671762186b996b898b66175))).map Grid.toRows)
private def box27686_28_gram1759_run32 : Option (Grid 12) := box27686_28_gram1759_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1759_run32_eq : (box27686_28_gram1759_run0.bind (run row27686Orientation.signs 10 0x86b996b898b696718671762186b996b898b66175)) = box27686_28_gram1759_run32 := by decide +kernel

private theorem box27686_28_gram1759_run : box27686_28_gram1757_right.bind (run row27686Orientation.signs 42 0x86b996b898b696718671762186b996b898b661759783967186717621983096b861758173807387a186717621617597837621983061a581738073a65376539143635287a1537143a75273817387a175a1a471a371) = box27686_28_gram1759_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x86b996b898b696718671762186b996b898b661759783967186717621983096b861758173807387a186717621617597837621983061a581738073a65376539143635287a1537143a75273817387a175a1a471a371 box27686_28_gram1759_run0_eq (box27686_28_gram1759_run32_eq)

def box27686_28_gram1759 : Tree 12 := .close 42 0x86b996b898b696718671762186b996b898b661759783967186717621983096b861758173807387a186717621617597837621983061a581738073a65376539143635287a1537143a75273817387a175a1a471a371
private theorem box27686_28_gram1759_checked : box27686_28_gram1759.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1757_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1759_run (by decide +kernel)

def box27686_28_gram1757 : Tree 12 := .split 7 0x6372217376536372327053717031 1 10 (90779292159760) box27686_28_gram1758 box27686_28_gram1759
private theorem box27686_28_gram1757_checked : box27686_28_gram1757.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1756_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1757_run box27686_28_gram1757_left_eq box27686_28_gram1757_right_eq box27686_28_gram1758_checked box27686_28_gram1759_checked

private def box27686_28_gram1760_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1756_right.bind (run row27686Orientation.signs 9 0x765321733270a2736372a072607253717031))).map Grid.toRows)
private def box27686_28_gram1760_run0 : Option (Grid 12) := box27686_28_gram1760_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1760_run0_eq : (box27686_28_gram1756_right.bind (run row27686Orientation.signs 9 0x765321733270a2736372a072607253717031)) = box27686_28_gram1760_run0 := by decide +kernel

private theorem box27686_28_gram1760_run : box27686_28_gram1756_right.bind (run row27686Orientation.signs 9 0x765321733270a2736372a072607253717031) = box27686_28_gram1760_run0 :=
  box27686_28_gram1760_run0_eq

private def box27686_28_gram1760_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1760_run0 0 0 1 10 (90779292159760) false).map Grid.toRows)
private def box27686_28_gram1760_left : Option (Grid 12) := box27686_28_gram1760_leftRows.map Grid.ofRows
private theorem box27686_28_gram1760_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1760_run0 0 0 1 10 (90779292159760) false = box27686_28_gram1760_left := by decide +kernel

private def box27686_28_gram1760_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1760_run0 0 0 1 10 (90779292159760) true).map Grid.toRows)
private def box27686_28_gram1760_right : Option (Grid 12) := box27686_28_gram1760_rightRows.map Grid.ofRows
private theorem box27686_28_gram1760_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1760_run0 0 0 1 10 (90779292159760) true = box27686_28_gram1760_right := by decide +kernel

private def box27686_28_gram1761_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1760_left.bind (run row27686Orientation.signs 17 0x61a56175a6537653635263709830527376536372537180737653637287a175a1a371))).map Grid.toRows)
private def box27686_28_gram1761_run0 : Option (Grid 12) := box27686_28_gram1761_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1761_run0_eq : (box27686_28_gram1760_left.bind (run row27686Orientation.signs 17 0x61a56175a6537653635263709830527376536372537180737653637287a175a1a371)) = box27686_28_gram1761_run0 := by decide +kernel

private theorem box27686_28_gram1761_run : box27686_28_gram1760_left.bind (run row27686Orientation.signs 17 0x61a56175a6537653635263709830527376536372537180737653637287a175a1a371) = box27686_28_gram1761_run0 :=
  box27686_28_gram1761_run0_eq

private def box27686_28_gram1761_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1761_run0 0 0 1 7 (-34332709842601) false).map Grid.toRows)
private def box27686_28_gram1761_left : Option (Grid 12) := box27686_28_gram1761_leftRows.map Grid.ofRows
private theorem box27686_28_gram1761_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1761_run0 0 0 1 7 (-34332709842601) false = box27686_28_gram1761_left := by decide +kernel

private def box27686_28_gram1761_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1761_run0 0 0 1 7 (-34332709842601) true).map Grid.toRows)
private def box27686_28_gram1761_right : Option (Grid 12) := box27686_28_gram1761_rightRows.map Grid.ofRows
private theorem box27686_28_gram1761_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1761_run0 0 0 1 7 (-34332709842601) true = box27686_28_gram1761_right := by decide +kernel

private def box27686_28_gram1762_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1761_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b686a5a67596756375978385739843a671537143719541762184a021a0849096b843a7617587a38673a0739143763287a175a1a4715471a37163714371a2717031))).map Grid.toRows)
private def box27686_28_gram1762_run0 : Option (Grid 12) := box27686_28_gram1762_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1762_run0_eq : (box27686_28_gram1761_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b686a5a67596756375978385739843a671537143719541762184a021a0849096b843a7617587a38673a0739143763287a175a1a4715471a37163714371a2717031)) = box27686_28_gram1762_run0 := by decide +kernel

private def box27686_28_gram1762_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1762_run0.bind (run row27686Orientation.signs 4 0x63b996b8b39898b6))).map Grid.toRows)
private def box27686_28_gram1762_run32 : Option (Grid 12) := box27686_28_gram1762_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1762_run32_eq : (box27686_28_gram1762_run0.bind (run row27686Orientation.signs 4 0x63b996b8b39898b6)) = box27686_28_gram1762_run32 := by decide +kernel

private theorem box27686_28_gram1762_run : box27686_28_gram1761_left.bind (run row27686Orientation.signs 36 0x63b996b8b39898b686a5a67596756375978385739843a671537143719541762184a021a0849096b843a7617587a38673a0739143763287a175a1a4715471a37163714371a2717031) = box27686_28_gram1762_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x63b996b8b39898b686a5a67596756375978385739843a671537143719541762184a021a0849096b843a7617587a38673a0739143763287a175a1a4715471a37163714371a2717031 box27686_28_gram1762_run0_eq (box27686_28_gram1762_run32_eq)

def box27686_28_gram1762 : Tree 12 := .close 36 0x63b996b8b39898b686a5a67596756375978385739843a671537143719541762184a021a0849096b843a7617587a38673a0739143763287a175a1a4715471a37163714371a2717031
private theorem box27686_28_gram1762_checked : box27686_28_gram1762.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1761_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1762_run (by decide +kernel)

private def box27686_28_gram1763_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1761_right.bind (run row27686Orientation.signs 32 0x826186b996b898b696758675617598a39783857382738173a97195715371762121a0327096b8617587a3a98397838673a0739143635287a175a1a371637153714371a27170317621))).map Grid.toRows)
private def box27686_28_gram1763_run0 : Option (Grid 12) := box27686_28_gram1763_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1763_run0_eq : (box27686_28_gram1761_right.bind (run row27686Orientation.signs 32 0x826186b996b898b696758675617598a39783857382738173a97195715371762121a0327096b8617587a3a98397838673a0739143635287a175a1a371637153714371a27170317621)) = box27686_28_gram1763_run0 := by decide +kernel

private def box27686_28_gram1763_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1763_run0.bind (run row27686Orientation.signs 4 0x826186b996b898b6))).map Grid.toRows)
private def box27686_28_gram1763_run32 : Option (Grid 12) := box27686_28_gram1763_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1763_run32_eq : (box27686_28_gram1763_run0.bind (run row27686Orientation.signs 4 0x826186b996b898b6)) = box27686_28_gram1763_run32 := by decide +kernel

private theorem box27686_28_gram1763_run : box27686_28_gram1761_right.bind (run row27686Orientation.signs 36 0x826186b996b898b696758675617598a39783857382738173a97195715371762121a0327096b8617587a3a98397838673a0739143635287a175a1a371637153714371a27170317621) = box27686_28_gram1763_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x826186b996b898b696758675617598a39783857382738173a97195715371762121a0327096b8617587a3a98397838673a0739143635287a175a1a371637153714371a27170317621 box27686_28_gram1763_run0_eq (box27686_28_gram1763_run32_eq)

def box27686_28_gram1763 : Tree 12 := .close 36 0x826186b996b898b696758675617598a39783857382738173a97195715371762121a0327096b8617587a3a98397838673a0739143635287a175a1a371637153714371a27170317621
private theorem box27686_28_gram1763_checked : box27686_28_gram1763.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1761_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1763_run (by decide +kernel)

def box27686_28_gram1761 : Tree 12 := .split 17 0x61a56175a6537653635263709830527376536372537180737653637287a175a1a371 1 7 (-34332709842601) box27686_28_gram1762 box27686_28_gram1763
private theorem box27686_28_gram1761_checked : box27686_28_gram1761.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1760_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1761_run box27686_28_gram1761_left_eq box27686_28_gram1761_right_eq box27686_28_gram1762_checked box27686_28_gram1763_checked

private def box27686_28_gram1764_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1760_right.bind (run row27686Orientation.signs 32 0x6082807260727681608186718261762186b996b898b6617596718671762196b86175867176216175762121a061a59783a65376539143635263709830827352738073765363725371a27143a7a0737653637287a175a1a471a371))).map Grid.toRows)
private def box27686_28_gram1764_run0 : Option (Grid 12) := box27686_28_gram1764_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1764_run0_eq : (box27686_28_gram1760_right.bind (run row27686Orientation.signs 32 0x6082807260727681608186718261762186b996b898b6617596718671762196b86175867176216175762121a061a59783a65376539143635263709830827352738073765363725371a27143a7a0737653637287a175a1a471a371)) = box27686_28_gram1764_run0 := by decide +kernel

private def box27686_28_gram1764_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1764_run0.bind (run row27686Orientation.signs 13 0x6082807260727681608186718261762186b996b898b661759671))).map Grid.toRows)
private def box27686_28_gram1764_run32 : Option (Grid 12) := box27686_28_gram1764_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1764_run32_eq : (box27686_28_gram1764_run0.bind (run row27686Orientation.signs 13 0x6082807260727681608186718261762186b996b898b661759671)) = box27686_28_gram1764_run32 := by decide +kernel

private theorem box27686_28_gram1764_run : box27686_28_gram1760_right.bind (run row27686Orientation.signs 45 0x6082807260727681608186718261762186b996b898b6617596718671762196b86175867176216175762121a061a59783a65376539143635263709830827352738073765363725371a27143a7a0737653637287a175a1a471a371) = box27686_28_gram1764_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x6082807260727681608186718261762186b996b898b6617596718671762196b86175867176216175762121a061a59783a65376539143635263709830827352738073765363725371a27143a7a0737653637287a175a1a471a371 box27686_28_gram1764_run0_eq (box27686_28_gram1764_run32_eq)

def box27686_28_gram1764 : Tree 12 := .close 45 0x6082807260727681608186718261762186b996b898b6617596718671762196b86175867176216175762121a061a59783a65376539143635263709830827352738073765363725371a27143a7a0737653637287a175a1a471a371
private theorem box27686_28_gram1764_checked : box27686_28_gram1764.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1760_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1764_run (by decide +kernel)

def box27686_28_gram1760 : Tree 12 := .split 9 0x765321733270a2736372a072607253717031 1 10 (90779292159760) box27686_28_gram1761 box27686_28_gram1764
private theorem box27686_28_gram1760_checked : box27686_28_gram1760.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1756_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1760_run box27686_28_gram1760_left_eq box27686_28_gram1760_right_eq box27686_28_gram1761_checked box27686_28_gram1764_checked

def box27686_28_gram1756 : Tree 12 := .split 1 0x75a1 3 7 (97407459372753) box27686_28_gram1757 box27686_28_gram1760
theorem box27686_28_gram1756_checked : box27686_28_gram1756.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1744_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1756_run box27686_28_gram1756_left_eq box27686_28_gram1756_right_eq box27686_28_gram1757_checked box27686_28_gram1760_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
