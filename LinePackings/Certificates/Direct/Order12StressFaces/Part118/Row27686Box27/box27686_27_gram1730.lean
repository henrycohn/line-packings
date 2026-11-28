module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

/-! # Gram checks for row 27686 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_27_gram1730_run : box27686_27_gram1729_left.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram1729_left :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram1729_left

private def box27686_27_gram1730_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1729_left 0 0 1 7 (-39416545444152) false).map Grid.toRows)
private def box27686_27_gram1730_left : Option (Grid 12) := box27686_27_gram1730_leftRows.map Grid.ofRows
private theorem box27686_27_gram1730_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1729_left 0 0 1 7 (-39416545444152) false = box27686_27_gram1730_left := by decide +kernel

private def box27686_27_gram1730_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1729_left 0 0 1 7 (-39416545444152) true).map Grid.toRows)
private def box27686_27_gram1730_right : Option (Grid 12) := box27686_27_gram1730_rightRows.map Grid.ofRows
private theorem box27686_27_gram1730_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1729_left 0 0 1 7 (-39416545444152) true = box27686_27_gram1730_right := by decide +kernel

private def box27686_27_gram1731_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1730_left.bind (run row27686Orientation.signs 4 0x43a775a1a471a371))).map Grid.toRows)
private def box27686_27_gram1731_run0 : Option (Grid 12) := box27686_27_gram1731_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1731_run0_eq : (box27686_27_gram1730_left.bind (run row27686Orientation.signs 4 0x43a775a1a471a371)) = box27686_27_gram1731_run0 := by decide +kernel

private theorem box27686_27_gram1731_run : box27686_27_gram1730_left.bind (run row27686Orientation.signs 4 0x43a775a1a471a371) = box27686_27_gram1731_run0 :=
  box27686_27_gram1731_run0_eq

private def box27686_27_gram1731_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1731_run0 0 0 3 7 (97080175932041) false).map Grid.toRows)
private def box27686_27_gram1731_left : Option (Grid 12) := box27686_27_gram1731_leftRows.map Grid.ofRows
private theorem box27686_27_gram1731_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1731_run0 0 0 3 7 (97080175932041) false = box27686_27_gram1731_left := by decide +kernel

private def box27686_27_gram1731_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1731_run0 0 0 3 7 (97080175932041) true).map Grid.toRows)
private def box27686_27_gram1731_right : Option (Grid 12) := box27686_27_gram1731_rightRows.map Grid.ofRows
private theorem box27686_27_gram1731_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1731_run0 0 0 3 7 (97080175932041) true = box27686_27_gram1731_right := by decide +kernel

private def box27686_27_gram1732_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1731_left.bind (run row27686Orientation.signs 17 0x637276536372984084a08493217380734031327087a3a073a072a371537143717031))).map Grid.toRows)
private def box27686_27_gram1732_run0 : Option (Grid 12) := box27686_27_gram1732_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1732_run0_eq : (box27686_27_gram1731_left.bind (run row27686Orientation.signs 17 0x637276536372984084a08493217380734031327087a3a073a072a371537143717031)) = box27686_27_gram1732_run0 := by decide +kernel

private theorem box27686_27_gram1732_run : box27686_27_gram1731_left.bind (run row27686Orientation.signs 17 0x637276536372984084a08493217380734031327087a3a073a072a371537143717031) = box27686_27_gram1732_run0 :=
  box27686_27_gram1732_run0_eq

private def box27686_27_gram1732_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1732_run0 0 0 1 10 (101651607059009) false).map Grid.toRows)
private def box27686_27_gram1732_left : Option (Grid 12) := box27686_27_gram1732_leftRows.map Grid.ofRows
private theorem box27686_27_gram1732_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1732_run0 0 0 1 10 (101651607059009) false = box27686_27_gram1732_left := by decide +kernel

private def box27686_27_gram1732_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1732_run0 0 0 1 10 (101651607059009) true).map Grid.toRows)
private def box27686_27_gram1732_right : Option (Grid 12) := box27686_27_gram1732_rightRows.map Grid.ofRows
private theorem box27686_27_gram1732_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1732_run0 0 0 1 10 (101651607059009) true = box27686_27_gram1732_right := by decide +kernel

private def box27686_27_gram1733_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1732_left.bind (run row27686Orientation.signs 32 0x826186b996b8967561758671762198406175762184a061a5978382738073a6537653635287a1954184938193527391436372537143a7765375a154a1a471a371))).map Grid.toRows)
private def box27686_27_gram1733_run0 : Option (Grid 12) := box27686_27_gram1733_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1733_run0_eq : (box27686_27_gram1732_left.bind (run row27686Orientation.signs 32 0x826186b996b8967561758671762198406175762184a061a5978382738073a6537653635287a1954184938193527391436372537143a7765375a154a1a471a371)) = box27686_27_gram1733_run0 := by decide +kernel

private theorem box27686_27_gram1733_run : box27686_27_gram1732_left.bind (run row27686Orientation.signs 32 0x826186b996b8967561758671762198406175762184a061a5978382738073a6537653635287a1954184938193527391436372537143a7765375a154a1a471a371) = box27686_27_gram1733_run0 :=
  box27686_27_gram1733_run0_eq

def box27686_27_gram1733 : Tree 12 := .close 32 0x826186b996b8967561758671762198406175762184a061a5978382738073a6537653635287a1954184938193527391436372537143a7765375a154a1a471a371
private theorem box27686_27_gram1733_checked : box27686_27_gram1733.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1732_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1733_run (by decide +kernel)

private def box27686_27_gram1734_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1732_right.bind (run row27686Orientation.signs 30 0x826186b996b8967561758671762161757621984061a5a65376536352954184938193978382735273807391436372537143a787a3765375a154a1a371))).map Grid.toRows)
private def box27686_27_gram1734_run0 : Option (Grid 12) := box27686_27_gram1734_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1734_run0_eq : (box27686_27_gram1732_right.bind (run row27686Orientation.signs 30 0x826186b996b8967561758671762161757621984061a5a65376536352954184938193978382735273807391436372537143a787a3765375a154a1a371)) = box27686_27_gram1734_run0 := by decide +kernel

private theorem box27686_27_gram1734_run : box27686_27_gram1732_right.bind (run row27686Orientation.signs 30 0x826186b996b8967561758671762161757621984061a5a65376536352954184938193978382735273807391436372537143a787a3765375a154a1a371) = box27686_27_gram1734_run0 :=
  box27686_27_gram1734_run0_eq

def box27686_27_gram1734 : Tree 12 := .close 30 0x826186b996b8967561758671762161757621984061a5a65376536352954184938193978382735273807391436372537143a787a3765375a154a1a371
private theorem box27686_27_gram1734_checked : box27686_27_gram1734.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1732_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1734_run (by decide +kernel)

def box27686_27_gram1732 : Tree 12 := .split 17 0x637276536372984084a08493217380734031327087a3a073a072a371537143717031 1 10 (101651607059009) box27686_27_gram1733 box27686_27_gram1734
private theorem box27686_27_gram1732_checked : box27686_27_gram1732.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1731_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1732_run box27686_27_gram1732_left_eq box27686_27_gram1732_right_eq box27686_27_gram1733_checked box27686_27_gram1734_checked

private def box27686_27_gram1735_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1731_right.bind (run row27686Orientation.signs 3 0x327050737031))).map Grid.toRows)
private def box27686_27_gram1735_run0 : Option (Grid 12) := box27686_27_gram1735_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1735_run0_eq : (box27686_27_gram1731_right.bind (run row27686Orientation.signs 3 0x327050737031)) = box27686_27_gram1735_run0 := by decide +kernel

private theorem box27686_27_gram1735_run : box27686_27_gram1731_right.bind (run row27686Orientation.signs 3 0x327050737031) = box27686_27_gram1735_run0 :=
  box27686_27_gram1735_run0_eq

private def box27686_27_gram1735_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1735_run0 0 0 1 10 (101651607059009) false).map Grid.toRows)
private def box27686_27_gram1735_left : Option (Grid 12) := box27686_27_gram1735_leftRows.map Grid.ofRows
private theorem box27686_27_gram1735_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1735_run0 0 0 1 10 (101651607059009) false = box27686_27_gram1735_left := by decide +kernel

private def box27686_27_gram1735_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1735_run0 0 0 1 10 (101651607059009) true).map Grid.toRows)
private def box27686_27_gram1735_right : Option (Grid 12) := box27686_27_gram1735_rightRows.map Grid.ofRows
private theorem box27686_27_gram1735_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1735_run0 0 0 1 10 (101651607059009) true = box27686_27_gram1735_right := by decide +kernel

private def box27686_27_gram1736_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1735_left.bind (run row27686Orientation.signs 16 0x9840503184a084935341403143a7a07380737653637287a175a154a1a471a371))).map Grid.toRows)
private def box27686_27_gram1736_run0 : Option (Grid 12) := box27686_27_gram1736_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1736_run0_eq : (box27686_27_gram1735_left.bind (run row27686Orientation.signs 16 0x9840503184a084935341403143a7a07380737653637287a175a154a1a471a371)) = box27686_27_gram1736_run0 := by decide +kernel

private theorem box27686_27_gram1736_run : box27686_27_gram1735_left.bind (run row27686Orientation.signs 16 0x9840503184a084935341403143a7a07380737653637287a175a154a1a471a371) = box27686_27_gram1736_run0 :=
  box27686_27_gram1736_run0_eq

private def box27686_27_gram1736_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1736_run0 0 0 1 7 (-45009775797126) false).map Grid.toRows)
private def box27686_27_gram1736_left : Option (Grid 12) := box27686_27_gram1736_leftRows.map Grid.ofRows
private theorem box27686_27_gram1736_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1736_run0 0 0 1 7 (-45009775797126) false = box27686_27_gram1736_left := by decide +kernel

private def box27686_27_gram1736_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1736_run0 0 0 1 7 (-45009775797126) true).map Grid.toRows)
private def box27686_27_gram1736_right : Option (Grid 12) := box27686_27_gram1736_rightRows.map Grid.ofRows
private theorem box27686_27_gram1736_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1736_run0 0 0 1 7 (-45009775797126) true = box27686_27_gram1736_right := by decide +kernel

private def box27686_27_gram1737_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1736_left.bind (run row27686Orientation.signs 32 0x86b996b89675867597838673857397539843763287a185a19571857163715371954184a06370327043a761a5a6756075819397838173a07380735073765391436372607287a175a154a1a4715471a3715371437132717031))).map Grid.toRows)
private def box27686_27_gram1737_run0 : Option (Grid 12) := box27686_27_gram1737_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1737_run0_eq : (box27686_27_gram1736_left.bind (run row27686Orientation.signs 32 0x86b996b89675867597838673857397539843763287a185a19571857163715371954184a06370327043a761a5a6756075819397838173a07380735073765391436372607287a175a154a1a4715471a3715371437132717031)) = box27686_27_gram1737_run0 := by decide +kernel

private def box27686_27_gram1737_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1737_run0.bind (run row27686Orientation.signs 12 0x86b996b89675867597838673857397539843763287a185a1))).map Grid.toRows)
private def box27686_27_gram1737_run32 : Option (Grid 12) := box27686_27_gram1737_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1737_run32_eq : (box27686_27_gram1737_run0.bind (run row27686Orientation.signs 12 0x86b996b89675867597838673857397539843763287a185a1)) = box27686_27_gram1737_run32 := by decide +kernel

private theorem box27686_27_gram1737_run : box27686_27_gram1736_left.bind (run row27686Orientation.signs 44 0x86b996b89675867597838673857397539843763287a185a19571857163715371954184a06370327043a761a5a6756075819397838173a07380735073765391436372607287a175a154a1a4715471a3715371437132717031) = box27686_27_gram1737_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x86b996b89675867597838673857397539843763287a185a19571857163715371954184a06370327043a761a5a6756075819397838173a07380735073765391436372607287a175a154a1a4715471a3715371437132717031 box27686_27_gram1737_run0_eq (box27686_27_gram1737_run32_eq)

def box27686_27_gram1737 : Tree 12 := .close 44 0x86b996b89675867597838673857397539843763287a185a19571857163715371954184a06370327043a761a5a6756075819397838173a07380735073765391436372607287a175a154a1a4715471a3715371437132717031
private theorem box27686_27_gram1737_checked : box27686_27_gram1737.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1736_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1737_run (by decide +kernel)

private def box27686_27_gram1738_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1736_right.bind (run row27686Orientation.signs 32 0x64a06490a68096806480864086b960a996b864a596758675849397838673857380739753a653984390436352763287a15471637153719541403184a032a063703270a94043a761a5a675607587a38193a98352738173a07380737653914390436372a072607275a154a1a4715471a371537143717031))).map Grid.toRows)
private def box27686_27_gram1738_run0 : Option (Grid 12) := box27686_27_gram1738_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1738_run0_eq : (box27686_27_gram1736_right.bind (run row27686Orientation.signs 32 0x64a06490a68096806480864086b960a996b864a596758675849397838673857380739753a653984390436352763287a15471637153719541403184a032a063703270a94043a761a5a675607587a38193a98352738173a07380737653914390436372a072607275a154a1a4715471a371537143717031)) = box27686_27_gram1738_run0 := by decide +kernel

private def box27686_27_gram1738_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1738_run0.bind (run row27686Orientation.signs 27 0x64a06490a68096806480864086b960a996b864a596758675849397838673857380739753a653984390436352763287a1547163715371))).map Grid.toRows)
private def box27686_27_gram1738_run32 : Option (Grid 12) := box27686_27_gram1738_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1738_run32_eq : (box27686_27_gram1738_run0.bind (run row27686Orientation.signs 27 0x64a06490a68096806480864086b960a996b864a596758675849397838673857380739753a653984390436352763287a1547163715371)) = box27686_27_gram1738_run32 := by decide +kernel

private theorem box27686_27_gram1738_run : box27686_27_gram1736_right.bind (run row27686Orientation.signs 59 0x64a06490a68096806480864086b960a996b864a596758675849397838673857380739753a653984390436352763287a15471637153719541403184a032a063703270a94043a761a5a675607587a38193a98352738173a07380737653914390436372a072607275a154a1a4715471a371537143717031) = box27686_27_gram1738_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x64a06490a68096806480864086b960a996b864a596758675849397838673857380739753a653984390436352763287a15471637153719541403184a032a063703270a94043a761a5a675607587a38193a98352738173a07380737653914390436372a072607275a154a1a4715471a371537143717031 box27686_27_gram1738_run0_eq (box27686_27_gram1738_run32_eq)

def box27686_27_gram1738 : Tree 12 := .close 59 0x64a06490a68096806480864086b960a996b864a596758675849397838673857380739753a653984390436352763287a15471637153719541403184a032a063703270a94043a761a5a675607587a38193a98352738173a07380737653914390436372a072607275a154a1a4715471a371537143717031
private theorem box27686_27_gram1738_checked : box27686_27_gram1738.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1736_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1738_run (by decide +kernel)

def box27686_27_gram1736 : Tree 12 := .split 16 0x9840503184a084935341403143a7a07380737653637287a175a154a1a471a371 1 7 (-45009775797126) box27686_27_gram1737 box27686_27_gram1738
private theorem box27686_27_gram1736_checked : box27686_27_gram1736.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1735_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1736_run box27686_27_gram1736_left_eq box27686_27_gram1736_right_eq box27686_27_gram1737_checked box27686_27_gram1738_checked

private def box27686_27_gram1739_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1735_right.bind (run row27686Orientation.signs 20 0x76536372984076536372503184a084935371403143a787a3a07380737653637287a175a1a471a371))).map Grid.toRows)
private def box27686_27_gram1739_run0 : Option (Grid 12) := box27686_27_gram1739_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1739_run0_eq : (box27686_27_gram1735_right.bind (run row27686Orientation.signs 20 0x76536372984076536372503184a084935371403143a787a3a07380737653637287a175a1a471a371)) = box27686_27_gram1739_run0 := by decide +kernel

private theorem box27686_27_gram1739_run : box27686_27_gram1735_right.bind (run row27686Orientation.signs 20 0x76536372984076536372503184a084935371403143a787a3a07380737653637287a175a1a471a371) = box27686_27_gram1739_run0 :=
  box27686_27_gram1739_run0_eq

private def box27686_27_gram1739_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1739_run0 0 0 1 7 (-45009775797126) false).map Grid.toRows)
private def box27686_27_gram1739_left : Option (Grid 12) := box27686_27_gram1739_leftRows.map Grid.ofRows
private theorem box27686_27_gram1739_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1739_run0 0 0 1 7 (-45009775797126) false = box27686_27_gram1739_left := by decide +kernel

private def box27686_27_gram1739_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1739_run0 0 0 1 7 (-45009775797126) true).map Grid.toRows)
private def box27686_27_gram1739_right : Option (Grid 12) := box27686_27_gram1739_rightRows.map Grid.ofRows
private theorem box27686_27_gram1739_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1739_run0 0 0 1 7 (-45009775797126) true = box27686_27_gram1739_right := by decide +kernel

private def box27686_27_gram1740_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1739_left.bind (run row27686Orientation.signs 32 0x7680762086b960a996b896758675978386738573807397539843763287a185a19541854184a063703270a940a67560758193a9838173a0738073507376539143a072607287a175a154a1a471a37163715371437132717031))).map Grid.toRows)
private def box27686_27_gram1740_run0 : Option (Grid 12) := box27686_27_gram1740_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1740_run0_eq : (box27686_27_gram1739_left.bind (run row27686Orientation.signs 32 0x7680762086b960a996b896758675978386738573807397539843763287a185a19541854184a063703270a940a67560758193a9838173a0738073507376539143a072607287a175a154a1a471a37163715371437132717031)) = box27686_27_gram1740_run0 := by decide +kernel

private def box27686_27_gram1740_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1740_run0.bind (run row27686Orientation.signs 12 0x7680762086b960a996b89675867597838673857380739753))).map Grid.toRows)
private def box27686_27_gram1740_run32 : Option (Grid 12) := box27686_27_gram1740_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1740_run32_eq : (box27686_27_gram1740_run0.bind (run row27686Orientation.signs 12 0x7680762086b960a996b89675867597838673857380739753)) = box27686_27_gram1740_run32 := by decide +kernel

private theorem box27686_27_gram1740_run : box27686_27_gram1739_left.bind (run row27686Orientation.signs 44 0x7680762086b960a996b896758675978386738573807397539843763287a185a19541854184a063703270a940a67560758193a9838173a0738073507376539143a072607287a175a154a1a471a37163715371437132717031) = box27686_27_gram1740_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x7680762086b960a996b896758675978386738573807397539843763287a185a19541854184a063703270a940a67560758193a9838173a0738073507376539143a072607287a175a154a1a471a37163715371437132717031 box27686_27_gram1740_run0_eq (box27686_27_gram1740_run32_eq)

def box27686_27_gram1740 : Tree 12 := .close 44 0x7680762086b960a996b896758675978386738573807397539843763287a185a19541854184a063703270a940a67560758193a9838173a0738073507376539143a072607287a175a154a1a471a37163715371437132717031
private theorem box27686_27_gram1740_checked : box27686_27_gram1740.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1739_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1740_run (by decide +kernel)

private def box27686_27_gram1741_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1739_right.bind (run row27686Orientation.signs 32 0x64a06490a6809680648086b960a996b864a59675867597838673857380739753a653984390436352763253719541403184a063703270a94043a732a7a675607587a3a9835273a07380737653914390436372a072607275a154a1a4715471a3716371537143717031))).map Grid.toRows)
private def box27686_27_gram1741_run0 : Option (Grid 12) := box27686_27_gram1741_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1741_run0_eq : (box27686_27_gram1739_right.bind (run row27686Orientation.signs 32 0x64a06490a6809680648086b960a996b864a59675867597838673857380739753a653984390436352763253719541403184a063703270a94043a732a7a675607587a3a9835273a07380737653914390436372a072607275a154a1a4715471a3716371537143717031)) = box27686_27_gram1741_run0 := by decide +kernel

private def box27686_27_gram1741_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1741_run0.bind (run row27686Orientation.signs 20 0x64a06490a6809680648086b960a996b864a59675867597838673857380739753a653984390436352))).map Grid.toRows)
private def box27686_27_gram1741_run32 : Option (Grid 12) := box27686_27_gram1741_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1741_run32_eq : (box27686_27_gram1741_run0.bind (run row27686Orientation.signs 20 0x64a06490a6809680648086b960a996b864a59675867597838673857380739753a653984390436352)) = box27686_27_gram1741_run32 := by decide +kernel

private theorem box27686_27_gram1741_run : box27686_27_gram1739_right.bind (run row27686Orientation.signs 52 0x64a06490a6809680648086b960a996b864a59675867597838673857380739753a653984390436352763253719541403184a063703270a94043a732a7a675607587a3a9835273a07380737653914390436372a072607275a154a1a4715471a3716371537143717031) = box27686_27_gram1741_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x64a06490a6809680648086b960a996b864a59675867597838673857380739753a653984390436352763253719541403184a063703270a94043a732a7a675607587a3a9835273a07380737653914390436372a072607275a154a1a4715471a3716371537143717031 box27686_27_gram1741_run0_eq (box27686_27_gram1741_run32_eq)

def box27686_27_gram1741 : Tree 12 := .close 52 0x64a06490a6809680648086b960a996b864a59675867597838673857380739753a653984390436352763253719541403184a063703270a94043a732a7a675607587a3a9835273a07380737653914390436372a072607275a154a1a4715471a3716371537143717031
private theorem box27686_27_gram1741_checked : box27686_27_gram1741.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1739_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1741_run (by decide +kernel)

def box27686_27_gram1739 : Tree 12 := .split 20 0x76536372984076536372503184a084935371403143a787a3a07380737653637287a175a1a471a371 1 7 (-45009775797126) box27686_27_gram1740 box27686_27_gram1741
private theorem box27686_27_gram1739_checked : box27686_27_gram1739.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1735_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1739_run box27686_27_gram1739_left_eq box27686_27_gram1739_right_eq box27686_27_gram1740_checked box27686_27_gram1741_checked

def box27686_27_gram1735 : Tree 12 := .split 3 0x327050737031 1 10 (101651607059009) box27686_27_gram1736 box27686_27_gram1739
private theorem box27686_27_gram1735_checked : box27686_27_gram1735.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1731_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1735_run box27686_27_gram1735_left_eq box27686_27_gram1735_right_eq box27686_27_gram1736_checked box27686_27_gram1739_checked

def box27686_27_gram1731 : Tree 12 := .split 4 0x43a775a1a471a371 3 7 (97080175932041) box27686_27_gram1732 box27686_27_gram1735
private theorem box27686_27_gram1731_checked : box27686_27_gram1731.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1730_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1731_run box27686_27_gram1731_left_eq box27686_27_gram1731_right_eq box27686_27_gram1732_checked box27686_27_gram1735_checked

private def box27686_27_gram1742_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1730_right.bind (run row27686Orientation.signs 2 0x87a175a1))).map Grid.toRows)
private def box27686_27_gram1742_run0 : Option (Grid 12) := box27686_27_gram1742_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1742_run0_eq : (box27686_27_gram1730_right.bind (run row27686Orientation.signs 2 0x87a175a1)) = box27686_27_gram1742_run0 := by decide +kernel

private theorem box27686_27_gram1742_run : box27686_27_gram1730_right.bind (run row27686Orientation.signs 2 0x87a175a1) = box27686_27_gram1742_run0 :=
  box27686_27_gram1742_run0_eq

private def box27686_27_gram1742_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1742_run0 0 0 3 7 (97080175932041) false).map Grid.toRows)
private def box27686_27_gram1742_left : Option (Grid 12) := box27686_27_gram1742_leftRows.map Grid.ofRows
private theorem box27686_27_gram1742_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1742_run0 0 0 3 7 (97080175932041) false = box27686_27_gram1742_left := by decide +kernel

private def box27686_27_gram1742_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1742_run0 0 0 3 7 (97080175932041) true).map Grid.toRows)
private def box27686_27_gram1742_right : Option (Grid 12) := box27686_27_gram1742_rightRows.map Grid.ofRows
private theorem box27686_27_gram1742_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1742_run0 0 0 3 7 (97080175932041) true = box27686_27_gram1742_right := by decide +kernel

private def box27686_27_gram1743_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1742_left.bind (run row27686Orientation.signs 10 0x6372765363722173849032708073a07253717031))).map Grid.toRows)
private def box27686_27_gram1743_run0 : Option (Grid 12) := box27686_27_gram1743_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1743_run0_eq : (box27686_27_gram1742_left.bind (run row27686Orientation.signs 10 0x6372765363722173849032708073a07253717031)) = box27686_27_gram1743_run0 := by decide +kernel

private theorem box27686_27_gram1743_run : box27686_27_gram1742_left.bind (run row27686Orientation.signs 10 0x6372765363722173849032708073a07253717031) = box27686_27_gram1743_run0 :=
  box27686_27_gram1743_run0_eq

private def box27686_27_gram1743_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1743_run0 0 0 1 10 (101651607059009) false).map Grid.toRows)
private def box27686_27_gram1743_left : Option (Grid 12) := box27686_27_gram1743_leftRows.map Grid.ofRows
private theorem box27686_27_gram1743_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1743_run0 0 0 1 10 (101651607059009) false = box27686_27_gram1743_left := by decide +kernel

private def box27686_27_gram1743_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1743_run0 0 0 1 10 (101651607059009) true).map Grid.toRows)
private def box27686_27_gram1743_right : Option (Grid 12) := box27686_27_gram1743_rightRows.map Grid.ofRows
private theorem box27686_27_gram1743_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1743_run0 0 0 1 10 (101651607059009) true = box27686_27_gram1743_right := by decide +kernel

private def box27686_27_gram1744_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1743_left.bind (run row27686Orientation.signs 32 0x826186b996b898b66175827387a196718671762196b861759783817387a1867176219830617581738073975387a19541762161a58173a65376539143635287a1537143a787a35273817375a154a1a471a371))).map Grid.toRows)
private def box27686_27_gram1744_run0 : Option (Grid 12) := box27686_27_gram1744_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1744_run0_eq : (box27686_27_gram1743_left.bind (run row27686Orientation.signs 32 0x826186b996b898b66175827387a196718671762196b861759783817387a1867176219830617581738073975387a19541762161a58173a65376539143635287a1537143a787a35273817375a154a1a471a371)) = box27686_27_gram1744_run0 := by decide +kernel

private def box27686_27_gram1744_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1744_run0.bind (run row27686Orientation.signs 9 0x826186b996b898b66175827387a196718671))).map Grid.toRows)
private def box27686_27_gram1744_run32 : Option (Grid 12) := box27686_27_gram1744_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1744_run32_eq : (box27686_27_gram1744_run0.bind (run row27686Orientation.signs 9 0x826186b996b898b66175827387a196718671)) = box27686_27_gram1744_run32 := by decide +kernel

private theorem box27686_27_gram1744_run : box27686_27_gram1743_left.bind (run row27686Orientation.signs 41 0x826186b996b898b66175827387a196718671762196b861759783817387a1867176219830617581738073975387a19541762161a58173a65376539143635287a1537143a787a35273817375a154a1a471a371) = box27686_27_gram1744_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x826186b996b898b66175827387a196718671762196b861759783817387a1867176219830617581738073975387a19541762161a58173a65376539143635287a1537143a787a35273817375a154a1a471a371 box27686_27_gram1744_run0_eq (box27686_27_gram1744_run32_eq)

def box27686_27_gram1744 : Tree 12 := .close 41 0x826186b996b898b66175827387a196718671762196b861759783817387a1867176219830617581738073975387a19541762161a58173a65376539143635287a1537143a787a35273817375a154a1a471a371
private theorem box27686_27_gram1744_checked : box27686_27_gram1744.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1743_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1744_run (by decide +kernel)

private def box27686_27_gram1745_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1743_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967186717621984096b861758173867176216175978397539541762184a0983061a58073a6537653914363525371405143a787a35273a073507375a154a150a1a471a371))).map Grid.toRows)
private def box27686_27_gram1745_run0 : Option (Grid 12) := box27686_27_gram1745_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1745_run0_eq : (box27686_27_gram1743_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967186717621984096b861758173867176216175978397539541762184a0983061a58073a6537653914363525371405143a787a35273a073507375a154a150a1a471a371)) = box27686_27_gram1745_run0 := by decide +kernel

private def box27686_27_gram1745_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1745_run0.bind (run row27686Orientation.signs 5 0x86b996b898b696718671))).map Grid.toRows)
private def box27686_27_gram1745_run32 : Option (Grid 12) := box27686_27_gram1745_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1745_run32_eq : (box27686_27_gram1745_run0.bind (run row27686Orientation.signs 5 0x86b996b898b696718671)) = box27686_27_gram1745_run32 := by decide +kernel

private theorem box27686_27_gram1745_run : box27686_27_gram1743_right.bind (run row27686Orientation.signs 37 0x86b996b898b6967186717621984096b861758173867176216175978397539541762184a0983061a58073a6537653914363525371405143a787a35273a073507375a154a150a1a471a371) = box27686_27_gram1745_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x86b996b898b6967186717621984096b861758173867176216175978397539541762184a0983061a58073a6537653914363525371405143a787a35273a073507375a154a150a1a471a371 box27686_27_gram1745_run0_eq (box27686_27_gram1745_run32_eq)

def box27686_27_gram1745 : Tree 12 := .close 37 0x86b996b898b6967186717621984096b861758173867176216175978397539541762184a0983061a58073a6537653914363525371405143a787a35273a073507375a154a150a1a471a371
private theorem box27686_27_gram1745_checked : box27686_27_gram1745.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1743_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1745_run (by decide +kernel)

def box27686_27_gram1743 : Tree 12 := .split 10 0x6372765363722173849032708073a07253717031 1 10 (101651607059009) box27686_27_gram1744 box27686_27_gram1745
private theorem box27686_27_gram1743_checked : box27686_27_gram1743.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1742_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1743_run box27686_27_gram1743_left_eq box27686_27_gram1743_right_eq box27686_27_gram1744_checked box27686_27_gram1745_checked

private def box27686_27_gram1746_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1742_right.bind (run row27686Orientation.signs 13 0x765363729830217380738490327087a38073a072a37153717031))).map Grid.toRows)
private def box27686_27_gram1746_run0 : Option (Grid 12) := box27686_27_gram1746_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1746_run0_eq : (box27686_27_gram1742_right.bind (run row27686Orientation.signs 13 0x765363729830217380738490327087a38073a072a37153717031)) = box27686_27_gram1746_run0 := by decide +kernel

private theorem box27686_27_gram1746_run : box27686_27_gram1742_right.bind (run row27686Orientation.signs 13 0x765363729830217380738490327087a38073a072a37153717031) = box27686_27_gram1746_run0 :=
  box27686_27_gram1746_run0_eq

private def box27686_27_gram1746_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1746_run0 0 0 1 10 (101651607059009) false).map Grid.toRows)
private def box27686_27_gram1746_left : Option (Grid 12) := box27686_27_gram1746_leftRows.map Grid.ofRows
private theorem box27686_27_gram1746_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1746_run0 0 0 1 10 (101651607059009) false = box27686_27_gram1746_left := by decide +kernel

private def box27686_27_gram1746_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1746_run0 0 0 1 10 (101651607059009) true).map Grid.toRows)
private def box27686_27_gram1746_right : Option (Grid 12) := box27686_27_gram1746_rightRows.map Grid.ofRows
private theorem box27686_27_gram1746_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1746_run0 0 0 1 10 (101651607059009) true = box27686_27_gram1746_right := by decide +kernel

private def box27686_27_gram1747_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1746_left.bind (run row27686Orientation.signs 32 0x86b996b898b696718671762196b86175867176216175762161a5a653765363529830978352738073914363725371983043a787a380737653637287a175a1a471a371))).map Grid.toRows)
private def box27686_27_gram1747_run0 : Option (Grid 12) := box27686_27_gram1747_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1747_run0_eq : (box27686_27_gram1746_left.bind (run row27686Orientation.signs 32 0x86b996b898b696718671762196b86175867176216175762161a5a653765363529830978352738073914363725371983043a787a380737653637287a175a1a471a371)) = box27686_27_gram1747_run0 := by decide +kernel

private def box27686_27_gram1747_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1747_run0.bind (run row27686Orientation.signs 1 0x86b9))).map Grid.toRows)
private def box27686_27_gram1747_run32 : Option (Grid 12) := box27686_27_gram1747_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1747_run32_eq : (box27686_27_gram1747_run0.bind (run row27686Orientation.signs 1 0x86b9)) = box27686_27_gram1747_run32 := by decide +kernel

private theorem box27686_27_gram1747_run : box27686_27_gram1746_left.bind (run row27686Orientation.signs 33 0x86b996b898b696718671762196b86175867176216175762161a5a653765363529830978352738073914363725371983043a787a380737653637287a175a1a471a371) = box27686_27_gram1747_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x86b996b898b696718671762196b86175867176216175762161a5a653765363529830978352738073914363725371983043a787a380737653637287a175a1a471a371 box27686_27_gram1747_run0_eq (box27686_27_gram1747_run32_eq)

def box27686_27_gram1747 : Tree 12 := .close 33 0x86b996b898b696718671762196b86175867176216175762161a5a653765363529830978352738073914363725371983043a787a380737653637287a175a1a471a371
private theorem box27686_27_gram1747_checked : box27686_27_gram1747.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1746_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1747_run (by decide +kernel)

private def box27686_27_gram1748_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1746_right.bind (run row27686Orientation.signs 32 0x98b698a3a382967186718261762186b996b898b696756175817387a18671762196b88675617586217621984061a5857381739753a65376536352954184a021a0a9409783a273827352738073914363725371405143a732a787a3a983a073507375a154a150a1a471a371))).map Grid.toRows)
private def box27686_27_gram1748_run0 : Option (Grid 12) := box27686_27_gram1748_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1748_run0_eq : (box27686_27_gram1746_right.bind (run row27686Orientation.signs 32 0x98b698a3a382967186718261762186b996b898b696756175817387a18671762196b88675617586217621984061a5857381739753a65376536352954184a021a0a9409783a273827352738073914363725371405143a732a787a3a983a073507375a154a150a1a471a371)) = box27686_27_gram1748_run0 := by decide +kernel

private def box27686_27_gram1748_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1748_run0.bind (run row27686Orientation.signs 21 0x98b698a3a382967186718261762186b996b898b696756175817387a18671762196b88675617586217621))).map Grid.toRows)
private def box27686_27_gram1748_run32 : Option (Grid 12) := box27686_27_gram1748_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1748_run32_eq : (box27686_27_gram1748_run0.bind (run row27686Orientation.signs 21 0x98b698a3a382967186718261762186b996b898b696756175817387a18671762196b88675617586217621)) = box27686_27_gram1748_run32 := by decide +kernel

private theorem box27686_27_gram1748_run : box27686_27_gram1746_right.bind (run row27686Orientation.signs 53 0x98b698a3a382967186718261762186b996b898b696756175817387a18671762196b88675617586217621984061a5857381739753a65376536352954184a021a0a9409783a273827352738073914363725371405143a732a787a3a983a073507375a154a150a1a471a371) = box27686_27_gram1748_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x98b698a3a382967186718261762186b996b898b696756175817387a18671762196b88675617586217621984061a5857381739753a65376536352954184a021a0a9409783a273827352738073914363725371405143a732a787a3a983a073507375a154a150a1a471a371 box27686_27_gram1748_run0_eq (box27686_27_gram1748_run32_eq)

def box27686_27_gram1748 : Tree 12 := .close 53 0x98b698a3a382967186718261762186b996b898b696756175817387a18671762196b88675617586217621984061a5857381739753a65376536352954184a021a0a9409783a273827352738073914363725371405143a732a787a3a983a073507375a154a150a1a471a371
private theorem box27686_27_gram1748_checked : box27686_27_gram1748.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1746_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1748_run (by decide +kernel)

def box27686_27_gram1746 : Tree 12 := .split 13 0x765363729830217380738490327087a38073a072a37153717031 1 10 (101651607059009) box27686_27_gram1747 box27686_27_gram1748
private theorem box27686_27_gram1746_checked : box27686_27_gram1746.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1742_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1746_run box27686_27_gram1746_left_eq box27686_27_gram1746_right_eq box27686_27_gram1747_checked box27686_27_gram1748_checked

def box27686_27_gram1742 : Tree 12 := .split 2 0x87a175a1 3 7 (97080175932041) box27686_27_gram1743 box27686_27_gram1746
private theorem box27686_27_gram1742_checked : box27686_27_gram1742.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1730_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1742_run box27686_27_gram1742_left_eq box27686_27_gram1742_right_eq box27686_27_gram1743_checked box27686_27_gram1746_checked

def box27686_27_gram1730 : Tree 12 := .split 0 0x0 1 7 (-39416545444152) box27686_27_gram1731 box27686_27_gram1742
theorem box27686_27_gram1730_checked : box27686_27_gram1730.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1729_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1730_run box27686_27_gram1730_left_eq box27686_27_gram1730_right_eq box27686_27_gram1731_checked box27686_27_gram1742_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
