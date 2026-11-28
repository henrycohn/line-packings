module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part61.Row17629Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part61.Row17629Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17629 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17629_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17629Pattern row17629Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box17629_7_start : Option (Grid 12) := box17629_7_startRows.map Grid.ofRows
private theorem box17629_7_start_eq : (some (angleStart row17629Pattern row17629Cuts (207112806300908, 207482242207841))) = box17629_7_start := by decide +kernel

private def box17629_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_7_start.bind (run row17629Orientation.signs 20 0x32404031432121303240403143213240432143203210426521644062745242b6a87561b476b2b062))).map Grid.toRows)
private def box17629_7_gram0_run0 : Option (Grid 12) := box17629_7_gram0_run0Rows.map Grid.ofRows
private theorem box17629_7_gram0_run0_eq : (box17629_7_start.bind (run row17629Orientation.signs 20 0x32404031432121303240403143213240432143203210426521644062745242b6a87561b476b2b062)) = box17629_7_gram0_run0 := by decide +kernel

private theorem box17629_7_gram0_run : box17629_7_start.bind (run row17629Orientation.signs 20 0x32404031432121303240403143213240432143203210426521644062745242b6a87561b476b2b062) = box17629_7_gram0_run0 :=
  box17629_7_gram0_run0_eq

private def box17629_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17629Orientation.signs box17629_7_gram0_run0 0 0 4 7 (-126921405952608) false).map Grid.toRows)
private def box17629_7_gram0_left : Option (Grid 12) := box17629_7_gram0_leftRows.map Grid.ofRows
private theorem box17629_7_gram0_left_eq : splitChild? row17629Orientation.signs box17629_7_gram0_run0 0 0 4 7 (-126921405952608) false = box17629_7_gram0_left := by decide +kernel

private def box17629_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17629Orientation.signs box17629_7_gram0_run0 0 0 4 7 (-126921405952608) true).map Grid.toRows)
private def box17629_7_gram0_right : Option (Grid 12) := box17629_7_gram0_rightRows.map Grid.ofRows
private theorem box17629_7_gram0_right_eq : splitChild? row17629Orientation.signs box17629_7_gram0_run0 0 0 4 7 (-126921405952608) true = box17629_7_gram0_right := by decide +kernel

private def box17629_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_7_gram0_left.bind (run row17629Orientation.signs 22 0xa185b34263426142213092b6b96094603240b042604240314321213032404031432121303240403143212130))).map Grid.toRows)
private def box17629_7_gram1_run0 : Option (Grid 12) := box17629_7_gram1_run0Rows.map Grid.ofRows
private theorem box17629_7_gram1_run0_eq : (box17629_7_gram0_left.bind (run row17629Orientation.signs 22 0xa185b34263426142213092b6b96094603240b042604240314321213032404031432121303240403143212130)) = box17629_7_gram1_run0 := by decide +kernel

private theorem box17629_7_gram1_run : box17629_7_gram0_left.bind (run row17629Orientation.signs 22 0xa185b34263426142213092b6b96094603240b042604240314321213032404031432121303240403143212130) = box17629_7_gram1_run0 :=
  box17629_7_gram1_run0_eq

private def box17629_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17629Orientation.signs box17629_7_gram1_run0 0 0 4 7 (-159660663675621) false).map Grid.toRows)
private def box17629_7_gram1_left : Option (Grid 12) := box17629_7_gram1_leftRows.map Grid.ofRows
private theorem box17629_7_gram1_left_eq : splitChild? row17629Orientation.signs box17629_7_gram1_run0 0 0 4 7 (-159660663675621) false = box17629_7_gram1_left := by decide +kernel

private def box17629_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17629Orientation.signs box17629_7_gram1_run0 0 0 4 7 (-159660663675621) true).map Grid.toRows)
private def box17629_7_gram1_right : Option (Grid 12) := box17629_7_gram1_rightRows.map Grid.ofRows
private theorem box17629_7_gram1_right_eq : splitChild? row17629Orientation.signs box17629_7_gram1_run0 0 0 4 7 (-159660663675621) true = box17629_7_gram1_right := by decide +kernel

private def box17629_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_7_gram1_left.bind (run row17629Orientation.signs 32 0x90769785768585b497a48693908398638072946276426342604274329240324063a9a3b894a784b67096409673957685a875987586b485b482b497a453649264869390839863907280729760946063a9a3b894a784b670969586a875987586b485b482b497a49264869390839863907280726342534297609460324063a9a3b894a784b67096987586b482b497a4926486936042403143219760213094a784b67096987586b497a486939243b3426342843297609460324094a77096987582b497a46042843240314321976094a77096a6b5ba74217497607096b76571a476b2764286b1a1b797a5a8758475b765b7a471a4ba747452b74297427642754271427042))).map Grid.toRows)
private def box17629_7_gram2_run0 : Option (Grid 12) := box17629_7_gram2_run0Rows.map Grid.ofRows
private theorem box17629_7_gram2_run0_eq : (box17629_7_gram1_left.bind (run row17629Orientation.signs 32 0x90769785768585b497a48693908398638072946276426342604274329240324063a9a3b894a784b67096409673957685a875987586b485b482b497a453649264869390839863907280729760946063a9a3b894a784b670969586a875987586b485b482b497a49264869390839863907280726342534297609460324063a9a3b894a784b67096987586b482b497a4926486936042403143219760213094a784b67096987586b497a486939243b3426342843297609460324094a77096987582b497a46042843240314321976094a77096a6b5ba74217497607096b76571a476b2764286b1a1b797a5a8758475b765b7a471a4ba747452b74297427642754271427042)) = box17629_7_gram2_run0 := by decide +kernel

private def box17629_7_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_7_gram2_run0.bind (run row17629Orientation.signs 32 0x90769785768585b497a48693908398638072946276426342604274329240324063a9a3b894a784b67096409673957685a875987586b485b482b497a453649264869390839863907280729760946063a9a3b894a784b670969586a875987586b485b482b497a49264869390839863907280726342534297609460324063a9a3b894a784b67096987586b482b497a4926486936042403143219760213094a784b67096987586b497a486939243b3426342843297609460324094a77096987582b497a4))).map Grid.toRows)
private def box17629_7_gram2_run32 : Option (Grid 12) := box17629_7_gram2_run32Rows.map Grid.ofRows
private theorem box17629_7_gram2_run32_eq : (box17629_7_gram2_run0.bind (run row17629Orientation.signs 32 0x90769785768585b497a48693908398638072946276426342604274329240324063a9a3b894a784b67096409673957685a875987586b485b482b497a453649264869390839863907280729760946063a9a3b894a784b670969586a875987586b485b482b497a49264869390839863907280726342534297609460324063a9a3b894a784b67096987586b482b497a4926486936042403143219760213094a784b67096987586b497a486939243b3426342843297609460324094a77096987582b497a4)) = box17629_7_gram2_run32 := by decide +kernel

private def box17629_7_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_7_gram2_run32.bind (run row17629Orientation.signs 32 0x90769785768585b497a48693908398638072946276426342604274329240324063a9a3b894a784b67096409673957685a875987586b485b482b497a453649264869390839863907280729760946063a9a3b894a784b670969586a875987586b485b482b497a49264869390839863907280726342534297609460324063a9a3b894a7))).map Grid.toRows)
private def box17629_7_gram2_run64 : Option (Grid 12) := box17629_7_gram2_run64Rows.map Grid.ofRows
private theorem box17629_7_gram2_run64_eq : (box17629_7_gram2_run32.bind (run row17629Orientation.signs 32 0x90769785768585b497a48693908398638072946276426342604274329240324063a9a3b894a784b67096409673957685a875987586b485b482b497a453649264869390839863907280729760946063a9a3b894a784b670969586a875987586b485b482b497a49264869390839863907280726342534297609460324063a9a3b894a7)) = box17629_7_gram2_run64 := by decide +kernel

private def box17629_7_gram2_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_7_gram2_run64.bind (run row17629Orientation.signs 32 0x90769785768585b497a48693908398638072946276426342604274329240324063a9a3b894a784b67096409673957685a875987586b485b482b497a4536492648693))).map Grid.toRows)
private def box17629_7_gram2_run96 : Option (Grid 12) := box17629_7_gram2_run96Rows.map Grid.ofRows
private theorem box17629_7_gram2_run96_eq : (box17629_7_gram2_run64.bind (run row17629Orientation.signs 32 0x90769785768585b497a48693908398638072946276426342604274329240324063a9a3b894a784b67096409673957685a875987586b485b482b497a4536492648693)) = box17629_7_gram2_run96 := by decide +kernel

private def box17629_7_gram2_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_7_gram2_run96.bind (run row17629Orientation.signs 1 0x9076))).map Grid.toRows)
private def box17629_7_gram2_run128 : Option (Grid 12) := box17629_7_gram2_run128Rows.map Grid.ofRows
private theorem box17629_7_gram2_run128_eq : (box17629_7_gram2_run96.bind (run row17629Orientation.signs 1 0x9076)) = box17629_7_gram2_run128 := by decide +kernel

private theorem box17629_7_gram2_run : box17629_7_gram1_left.bind (run row17629Orientation.signs 129 0x90769785768585b497a48693908398638072946276426342604274329240324063a9a3b894a784b67096409673957685a875987586b485b482b497a453649264869390839863907280729760946063a9a3b894a784b670969586a875987586b485b482b497a49264869390839863907280726342534297609460324063a9a3b894a784b67096987586b482b497a4926486936042403143219760213094a784b67096987586b497a486939243b3426342843297609460324094a77096987582b497a46042843240314321976094a77096a6b5ba74217497607096b76571a476b2764286b1a1b797a5a8758475b765b7a471a4ba747452b74297427642754271427042) = box17629_7_gram2_run128 :=
  run_from_eq row17629Orientation.signs 32 97 0x90769785768585b497a48693908398638072946276426342604274329240324063a9a3b894a784b67096409673957685a875987586b485b482b497a453649264869390839863907280729760946063a9a3b894a784b670969586a875987586b485b482b497a49264869390839863907280726342534297609460324063a9a3b894a784b67096987586b482b497a4926486936042403143219760213094a784b67096987586b497a486939243b3426342843297609460324094a77096987582b497a46042843240314321976094a77096a6b5ba74217497607096b76571a476b2764286b1a1b797a5a8758475b765b7a471a4ba747452b74297427642754271427042 box17629_7_gram2_run0_eq (run_from_eq row17629Orientation.signs 32 65 0x90769785768585b497a48693908398638072946276426342604274329240324063a9a3b894a784b67096409673957685a875987586b485b482b497a453649264869390839863907280729760946063a9a3b894a784b670969586a875987586b485b482b497a49264869390839863907280726342534297609460324063a9a3b894a784b67096987586b482b497a4926486936042403143219760213094a784b67096987586b497a486939243b3426342843297609460324094a77096987582b497a4 box17629_7_gram2_run32_eq (run_from_eq row17629Orientation.signs 32 33 0x90769785768585b497a48693908398638072946276426342604274329240324063a9a3b894a784b67096409673957685a875987586b485b482b497a453649264869390839863907280729760946063a9a3b894a784b670969586a875987586b485b482b497a49264869390839863907280726342534297609460324063a9a3b894a7 box17629_7_gram2_run64_eq (run_from_eq row17629Orientation.signs 32 1 0x90769785768585b497a48693908398638072946276426342604274329240324063a9a3b894a784b67096409673957685a875987586b485b482b497a4536492648693 box17629_7_gram2_run96_eq (box17629_7_gram2_run128_eq))))

def box17629_7_gram2 : Tree 12 := .close 129 0x90769785768585b497a48693908398638072946276426342604274329240324063a9a3b894a784b67096409673957685a875987586b485b482b497a453649264869390839863907280729760946063a9a3b894a784b670969586a875987586b485b482b497a49264869390839863907280726342534297609460324063a9a3b894a784b67096987586b482b497a4926486936042403143219760213094a784b67096987586b497a486939243b3426342843297609460324094a77096987582b497a46042843240314321976094a77096a6b5ba74217497607096b76571a476b2764286b1a1b797a5a8758475b765b7a471a4ba747452b74297427642754271427042
private theorem box17629_7_gram2_checked : box17629_7_gram2.checkToFrom row17629Orientation.signs (fun _ => false) box17629_7_gram1_left = true :=
  Tree.checkToFrom_close_eq box17629_7_gram2_run (by decide +kernel)

private def box17629_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_7_gram1_right.bind (run row17629Orientation.signs 8 0x71a4a1b4ba74b78171a4a1b4ba74b742))).map Grid.toRows)
private def box17629_7_gram3_run0 : Option (Grid 12) := box17629_7_gram3_run0Rows.map Grid.ofRows
private theorem box17629_7_gram3_run0_eq : (box17629_7_gram1_right.bind (run row17629Orientation.signs 8 0x71a4a1b4ba74b78171a4a1b4ba74b742)) = box17629_7_gram3_run0 := by decide +kernel

private theorem box17629_7_gram3_run : box17629_7_gram1_right.bind (run row17629Orientation.signs 8 0x71a4a1b4ba74b78171a4a1b4ba74b742) = box17629_7_gram3_run0 :=
  box17629_7_gram3_run0_eq

private def box17629_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17629Orientation.signs box17629_7_gram3_run0 0 0 4 7 (-143291034814115) false).map Grid.toRows)
private def box17629_7_gram3_left : Option (Grid 12) := box17629_7_gram3_leftRows.map Grid.ofRows
private theorem box17629_7_gram3_left_eq : splitChild? row17629Orientation.signs box17629_7_gram3_run0 0 0 4 7 (-143291034814115) false = box17629_7_gram3_left := by decide +kernel

private def box17629_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17629Orientation.signs box17629_7_gram3_run0 0 0 4 7 (-143291034814115) true).map Grid.toRows)
private def box17629_7_gram3_right : Option (Grid 12) := box17629_7_gram3_rightRows.map Grid.ofRows
private theorem box17629_7_gram3_right_eq : splitChild? row17629Orientation.signs box17629_7_gram3_run0 0 0 4 7 (-143291034814115) true = box17629_7_gram3_right := by decide +kernel

private def box17629_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_7_gram3_left.bind (run row17629Orientation.signs 6 0x71a4a2b5a1b4b7a4ba74b781))).map Grid.toRows)
private def box17629_7_gram4_run0 : Option (Grid 12) := box17629_7_gram4_run0Rows.map Grid.ofRows
private theorem box17629_7_gram4_run0_eq : (box17629_7_gram3_left.bind (run row17629Orientation.signs 6 0x71a4a2b5a1b4b7a4ba74b781)) = box17629_7_gram4_run0 := by decide +kernel

private theorem box17629_7_gram4_run : box17629_7_gram3_left.bind (run row17629Orientation.signs 6 0x71a4a2b5a1b4b7a4ba74b781) = box17629_7_gram4_run0 :=
  box17629_7_gram4_run0_eq

private def box17629_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17629Orientation.signs box17629_7_gram4_run0 0 0 4 7 (-151475849244868) false).map Grid.toRows)
private def box17629_7_gram4_left : Option (Grid 12) := box17629_7_gram4_leftRows.map Grid.ofRows
private theorem box17629_7_gram4_left_eq : splitChild? row17629Orientation.signs box17629_7_gram4_run0 0 0 4 7 (-151475849244868) false = box17629_7_gram4_left := by decide +kernel

private def box17629_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17629Orientation.signs box17629_7_gram4_run0 0 0 4 7 (-151475849244868) true).map Grid.toRows)
private def box17629_7_gram4_right : Option (Grid 12) := box17629_7_gram4_rightRows.map Grid.ofRows
private theorem box17629_7_gram4_right_eq : splitChild? row17629Orientation.signs box17629_7_gram4_run0 0 0 4 7 (-151475849244868) true = box17629_7_gram4_right := by decide +kernel

private def box17629_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_7_gram4_left.bind (run row17629Orientation.signs 16 0x613063a960a9a0b2ba72a072a642a3426142b781a2b771a4ba74a2742174b781))).map Grid.toRows)
private def box17629_7_gram5_run0 : Option (Grid 12) := box17629_7_gram5_run0Rows.map Grid.ofRows
private theorem box17629_7_gram5_run0_eq : (box17629_7_gram4_left.bind (run row17629Orientation.signs 16 0x613063a960a9a0b2ba72a072a642a3426142b781a2b771a4ba74a2742174b781)) = box17629_7_gram5_run0 := by decide +kernel

private theorem box17629_7_gram5_run : box17629_7_gram4_left.bind (run row17629Orientation.signs 16 0x613063a960a9a0b2ba72a072a642a3426142b781a2b771a4ba74a2742174b781) = box17629_7_gram5_run0 :=
  box17629_7_gram5_run0_eq

def box17629_7_gram5 : Tree 12 := .close 16 0x613063a960a9a0b2ba72a072a642a3426142b781a2b771a4ba74a2742174b781
private theorem box17629_7_gram5_checked : box17629_7_gram5.checkToFrom row17629Orientation.signs (fun _ => false) box17629_7_gram4_left = true :=
  Tree.checkToFrom_close_eq box17629_7_gram5_run (by decide +kernel)

private def box17629_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_7_gram4_right.bind (run row17629Orientation.signs 3 0xb472b742b781))).map Grid.toRows)
private def box17629_7_gram6_run0 : Option (Grid 12) := box17629_7_gram6_run0Rows.map Grid.ofRows
private theorem box17629_7_gram6_run0_eq : (box17629_7_gram4_right.bind (run row17629Orientation.signs 3 0xb472b742b781)) = box17629_7_gram6_run0 := by decide +kernel

private theorem box17629_7_gram6_run : box17629_7_gram4_right.bind (run row17629Orientation.signs 3 0xb472b742b781) = box17629_7_gram6_run0 :=
  box17629_7_gram6_run0_eq

def box17629_7_gram6 : Tree 12 := .close 3 0xb472b742b781
private theorem box17629_7_gram6_checked : box17629_7_gram6.checkToFrom row17629Orientation.signs (fun _ => false) box17629_7_gram4_right = true :=
  Tree.checkToFrom_close_eq box17629_7_gram6_run (by decide +kernel)

def box17629_7_gram4 : Tree 12 := .split 6 0x71a4a2b5a1b4b7a4ba74b781 4 7 (-151475849244868) box17629_7_gram5 box17629_7_gram6
private theorem box17629_7_gram4_checked : box17629_7_gram4.checkToFrom row17629Orientation.signs (fun _ => false) box17629_7_gram3_left = true :=
  Tree.checkToFrom_split_eq box17629_7_gram4_run box17629_7_gram4_left_eq box17629_7_gram4_right_eq box17629_7_gram5_checked box17629_7_gram6_checked

private def box17629_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_7_gram3_right.bind (run row17629Orientation.signs 7 0x63a9a3b8a8b7ba74a674b7427642))).map Grid.toRows)
private def box17629_7_gram7_run0 : Option (Grid 12) := box17629_7_gram7_run0Rows.map Grid.ofRows
private theorem box17629_7_gram7_run0_eq : (box17629_7_gram3_right.bind (run row17629Orientation.signs 7 0x63a9a3b8a8b7ba74a674b7427642)) = box17629_7_gram7_run0 := by decide +kernel

private theorem box17629_7_gram7_run : box17629_7_gram3_right.bind (run row17629Orientation.signs 7 0x63a9a3b8a8b7ba74a674b7427642) = box17629_7_gram7_run0 :=
  box17629_7_gram7_run0_eq

def box17629_7_gram7 : Tree 12 := .close 7 0x63a9a3b8a8b7ba74a674b7427642
private theorem box17629_7_gram7_checked : box17629_7_gram7.checkToFrom row17629Orientation.signs (fun _ => false) box17629_7_gram3_right = true :=
  Tree.checkToFrom_close_eq box17629_7_gram7_run (by decide +kernel)

def box17629_7_gram3 : Tree 12 := .split 8 0x71a4a1b4ba74b78171a4a1b4ba74b742 4 7 (-143291034814115) box17629_7_gram4 box17629_7_gram7
private theorem box17629_7_gram3_checked : box17629_7_gram3.checkToFrom row17629Orientation.signs (fun _ => false) box17629_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box17629_7_gram3_run box17629_7_gram3_left_eq box17629_7_gram3_right_eq box17629_7_gram4_checked box17629_7_gram7_checked

def box17629_7_gram1 : Tree 12 := .split 22 0xa185b34263426142213092b6b96094603240b042604240314321213032404031432121303240403143212130 4 7 (-159660663675621) box17629_7_gram2 box17629_7_gram3
private theorem box17629_7_gram1_checked : box17629_7_gram1.checkToFrom row17629Orientation.signs (fun _ => false) box17629_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box17629_7_gram1_run box17629_7_gram1_left_eq box17629_7_gram1_right_eq box17629_7_gram2_checked box17629_7_gram3_checked

private def box17629_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17629_7_gram0_right.bind (run row17629Orientation.signs 7 0x73b8b7657642b342734243212130))).map Grid.toRows)
private def box17629_7_gram8_run0 : Option (Grid 12) := box17629_7_gram8_run0Rows.map Grid.ofRows
private theorem box17629_7_gram8_run0_eq : (box17629_7_gram0_right.bind (run row17629Orientation.signs 7 0x73b8b7657642b342734243212130)) = box17629_7_gram8_run0 := by decide +kernel

private theorem box17629_7_gram8_run : box17629_7_gram0_right.bind (run row17629Orientation.signs 7 0x73b8b7657642b342734243212130) = box17629_7_gram8_run0 :=
  box17629_7_gram8_run0_eq

def box17629_7_gram8 : Tree 12 := .close 7 0x73b8b7657642b342734243212130
private theorem box17629_7_gram8_checked : box17629_7_gram8.checkToFrom row17629Orientation.signs (fun _ => false) box17629_7_gram0_right = true :=
  Tree.checkToFrom_close_eq box17629_7_gram8_run (by decide +kernel)

def box17629_7_gram0 : Tree 12 := .split 20 0x32404031432121303240403143213240432143203210426521644062745242b6a87561b476b2b062 4 7 (-126921405952608) box17629_7_gram1 box17629_7_gram8
private theorem box17629_7_gram0_checked : box17629_7_gram0.checkToFrom row17629Orientation.signs (fun _ => false) box17629_7_start = true :=
  Tree.checkToFrom_split_eq box17629_7_gram0_run box17629_7_gram0_left_eq box17629_7_gram0_right_eq box17629_7_gram1_checked box17629_7_gram8_checked

def box17629_7 : CoherenceTree 12 := .box box17629_7_gram0

theorem box17629_7_checked : box17629_7.withAngles row17629Pattern row17629Orientation.signs row17629Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17629Pattern) (s := row17629Orientation.signs) (cuts := row17629Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box17629_7_gram0)
    box17629_7_start_eq box17629_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
