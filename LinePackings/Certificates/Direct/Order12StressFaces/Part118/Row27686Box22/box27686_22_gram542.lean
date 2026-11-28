module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

/-! # Gram checks for row 27686 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_22_gram542_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram506_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_22_gram542_run0 : Option (Grid 12) := box27686_22_gram542_run0Rows.map Grid.ofRows
private theorem box27686_22_gram542_run0_eq : (box27686_22_gram506_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_22_gram542_run0 := by decide +kernel

private theorem box27686_22_gram542_run : box27686_22_gram506_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_22_gram542_run0 :=
  box27686_22_gram542_run0_eq

private def box27686_22_gram542_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram542_run0 0 0 3 7 (-17129694464417) false).map Grid.toRows)
private def box27686_22_gram542_left : Option (Grid 12) := box27686_22_gram542_leftRows.map Grid.ofRows
private theorem box27686_22_gram542_left_eq : splitChild? row27686Orientation.signs box27686_22_gram542_run0 0 0 3 7 (-17129694464417) false = box27686_22_gram542_left := by decide +kernel

private def box27686_22_gram542_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram542_run0 0 0 3 7 (-17129694464417) true).map Grid.toRows)
private def box27686_22_gram542_right : Option (Grid 12) := box27686_22_gram542_rightRows.map Grid.ofRows
private theorem box27686_22_gram542_right_eq : splitChild? row27686Orientation.signs box27686_22_gram542_run0 0 0 3 7 (-17129694464417) true = box27686_22_gram542_right := by decide +kernel

private def box27686_22_gram543_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram542_left.bind (run row27686Orientation.signs 32 0x21732130632032102173605264512130321050312130321052732173985395438571547153718431a031403132a0213087a375a3a273a073a3715371437170313270))).map Grid.toRows)
private def box27686_22_gram543_run0 : Option (Grid 12) := box27686_22_gram543_run0Rows.map Grid.ofRows
private theorem box27686_22_gram543_run0_eq : (box27686_22_gram542_left.bind (run row27686Orientation.signs 32 0x21732130632032102173605264512130321050312130321052732173985395438571547153718431a031403132a0213087a375a3a273a073a3715371437170313270)) = box27686_22_gram543_run0 := by decide +kernel

private def box27686_22_gram543_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram543_run0.bind (run row27686Orientation.signs 1 0x2173))).map Grid.toRows)
private def box27686_22_gram543_run32 : Option (Grid 12) := box27686_22_gram543_run32Rows.map Grid.ofRows
private theorem box27686_22_gram543_run32_eq : (box27686_22_gram543_run0.bind (run row27686Orientation.signs 1 0x2173)) = box27686_22_gram543_run32 := by decide +kernel

private theorem box27686_22_gram543_run : box27686_22_gram542_left.bind (run row27686Orientation.signs 33 0x21732130632032102173605264512130321050312130321052732173985395438571547153718431a031403132a0213087a375a3a273a073a3715371437170313270) = box27686_22_gram543_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x21732130632032102173605264512130321050312130321052732173985395438571547153718431a031403132a0213087a375a3a273a073a3715371437170313270 box27686_22_gram543_run0_eq (box27686_22_gram543_run32_eq)

private def box27686_22_gram543_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram543_run32 0 0 1 7 (-82539853424831) false).map Grid.toRows)
private def box27686_22_gram543_left : Option (Grid 12) := box27686_22_gram543_leftRows.map Grid.ofRows
private theorem box27686_22_gram543_left_eq : splitChild? row27686Orientation.signs box27686_22_gram543_run32 0 0 1 7 (-82539853424831) false = box27686_22_gram543_left := by decide +kernel

private def box27686_22_gram543_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram543_run32 0 0 1 7 (-82539853424831) true).map Grid.toRows)
private def box27686_22_gram543_right : Option (Grid 12) := box27686_22_gram543_rightRows.map Grid.ofRows
private theorem box27686_22_gram543_right_eq : splitChild? row27686Orientation.signs box27686_22_gram543_run32 0 0 1 7 (-82539853424831) true = box27686_22_gram543_right := by decide +kernel

private def box27686_22_gram544_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram543_left.bind (run row27686Orientation.signs 26 0x32a0974090a397415041a03150314031a9409840914087a380a38493a2735273a073914375a1a4718471a3715371437170313210))).map Grid.toRows)
private def box27686_22_gram544_run0 : Option (Grid 12) := box27686_22_gram544_run0Rows.map Grid.ofRows
private theorem box27686_22_gram544_run0_eq : (box27686_22_gram543_left.bind (run row27686Orientation.signs 26 0x32a0974090a397415041a03150314031a9409840914087a380a38493a2735273a073914375a1a4718471a3715371437170313210)) = box27686_22_gram544_run0 := by decide +kernel

private theorem box27686_22_gram544_run : box27686_22_gram543_left.bind (run row27686Orientation.signs 26 0x32a0974090a397415041a03150314031a9409840914087a380a38493a2735273a073914375a1a4718471a3715371437170313210) = box27686_22_gram544_run0 :=
  box27686_22_gram544_run0_eq

private def box27686_22_gram544_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram544_run0 0 0 1 10 (150992513048507) false).map Grid.toRows)
private def box27686_22_gram544_left : Option (Grid 12) := box27686_22_gram544_leftRows.map Grid.ofRows
private theorem box27686_22_gram544_left_eq : splitChild? row27686Orientation.signs box27686_22_gram544_run0 0 0 1 10 (150992513048507) false = box27686_22_gram544_left := by decide +kernel

private def box27686_22_gram544_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram544_run0 0 0 1 10 (150992513048507) true).map Grid.toRows)
private def box27686_22_gram544_right : Option (Grid 12) := box27686_22_gram544_rightRows.map Grid.ofRows
private theorem box27686_22_gram544_right_eq : splitChild? row27686Orientation.signs box27686_22_gram544_run0 0 0 1 10 (150992513048507) true = box27686_22_gram544_right := by decide +kernel

private def box27686_22_gram545_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram544_left.bind (run row27686Orientation.signs 24 0x605232a061a590a3a2735273a653635232a0a94090a3a273527332a0a94090a3a273a04132a0a94087a175a1a471a031))).map Grid.toRows)
private def box27686_22_gram545_run0 : Option (Grid 12) := box27686_22_gram545_run0Rows.map Grid.ofRows
private theorem box27686_22_gram545_run0_eq : (box27686_22_gram544_left.bind (run row27686Orientation.signs 24 0x605232a061a590a3a2735273a653635232a0a94090a3a273527332a0a94090a3a273a04132a0a94087a175a1a471a031)) = box27686_22_gram545_run0 := by decide +kernel

private theorem box27686_22_gram545_run : box27686_22_gram544_left.bind (run row27686Orientation.signs 24 0x605232a061a590a3a2735273a653635232a0a94090a3a273527332a0a94090a3a273a04132a0a94087a175a1a471a031) = box27686_22_gram545_run0 :=
  box27686_22_gram545_run0_eq

private def box27686_22_gram545_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram545_run0 0 0 3 7 (-23055117899487) false).map Grid.toRows)
private def box27686_22_gram545_left : Option (Grid 12) := box27686_22_gram545_leftRows.map Grid.ofRows
private theorem box27686_22_gram545_left_eq : splitChild? row27686Orientation.signs box27686_22_gram545_run0 0 0 3 7 (-23055117899487) false = box27686_22_gram545_left := by decide +kernel

private def box27686_22_gram545_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram545_run0 0 0 3 7 (-23055117899487) true).map Grid.toRows)
private def box27686_22_gram545_right : Option (Grid 12) := box27686_22_gram545_rightRows.map Grid.ofRows
private theorem box27686_22_gram545_right_eq : splitChild? row27686Orientation.signs box27686_22_gram545_run0 0 0 3 7 (-23055117899487) true = box27686_22_gram545_right := by decide +kernel

private def box27686_22_gram546_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram545_left.bind (run row27686Orientation.signs 32 0x7693967397537692956263527691973132a09140961096b863b8b39861a592a390a39873a27352739173a65363526052763253715031862132a0a94097402130321086b9b3a861a587a375a39873a273827352732173a073a6536352a3715371973170319610))).map Grid.toRows)
private def box27686_22_gram546_run0 : Option (Grid 12) := box27686_22_gram546_run0Rows.map Grid.ofRows
private theorem box27686_22_gram546_run0_eq : (box27686_22_gram545_left.bind (run row27686Orientation.signs 32 0x7693967397537692956263527691973132a09140961096b863b8b39861a592a390a39873a27352739173a65363526052763253715031862132a0a94097402130321086b9b3a861a587a375a39873a273827352732173a073a6536352a3715371973170319610)) = box27686_22_gram546_run0 := by decide +kernel

private def box27686_22_gram546_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram546_run0.bind (run row27686Orientation.signs 19 0x7693967397537692956263527691973132a09140961096b863b8b39861a592a390a39873a273))).map Grid.toRows)
private def box27686_22_gram546_run32 : Option (Grid 12) := box27686_22_gram546_run32Rows.map Grid.ofRows
private theorem box27686_22_gram546_run32_eq : (box27686_22_gram546_run0.bind (run row27686Orientation.signs 19 0x7693967397537692956263527691973132a09140961096b863b8b39861a592a390a39873a273)) = box27686_22_gram546_run32 := by decide +kernel

private theorem box27686_22_gram546_run : box27686_22_gram545_left.bind (run row27686Orientation.signs 51 0x7693967397537692956263527691973132a09140961096b863b8b39861a592a390a39873a27352739173a65363526052763253715031862132a0a94097402130321086b9b3a861a587a375a39873a273827352732173a073a6536352a3715371973170319610) = box27686_22_gram546_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x7693967397537692956263527691973132a09140961096b863b8b39861a592a390a39873a27352739173a65363526052763253715031862132a0a94097402130321086b9b3a861a587a375a39873a273827352732173a073a6536352a3715371973170319610 box27686_22_gram546_run0_eq (box27686_22_gram546_run32_eq)

def box27686_22_gram546 : Tree 12 := .close 51 0x7693967397537692956263527691973132a09140961096b863b8b39861a592a390a39873a27352739173a65363526052763253715031862132a0a94097402130321086b9b3a861a587a375a39873a273827352732173a073a6536352a3715371973170319610
private theorem box27686_22_gram546_checked : box27686_22_gram546.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram545_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram546_run (by decide +kernel)

private def box27686_22_gram547_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram545_right.bind (run row27686Orientation.signs 32 0x76939673975376929562635276916371973132a0961096b861a592a390a39873a2735273a653635260527632862132a0a9409740914086b987a390a39873a2738273527381732173a073a37170319610))).map Grid.toRows)
private def box27686_22_gram547_run0 : Option (Grid 12) := box27686_22_gram547_run0Rows.map Grid.ofRows
private theorem box27686_22_gram547_run0_eq : (box27686_22_gram545_right.bind (run row27686Orientation.signs 32 0x76939673975376929562635276916371973132a0961096b861a592a390a39873a2735273a653635260527632862132a0a9409740914086b987a390a39873a2738273527381732173a073a37170319610)) = box27686_22_gram547_run0 := by decide +kernel

private def box27686_22_gram547_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram547_run0.bind (run row27686Orientation.signs 8 0x76939673975376929562635276916371))).map Grid.toRows)
private def box27686_22_gram547_run32 : Option (Grid 12) := box27686_22_gram547_run32Rows.map Grid.ofRows
private theorem box27686_22_gram547_run32_eq : (box27686_22_gram547_run0.bind (run row27686Orientation.signs 8 0x76939673975376929562635276916371)) = box27686_22_gram547_run32 := by decide +kernel

private theorem box27686_22_gram547_run : box27686_22_gram545_right.bind (run row27686Orientation.signs 40 0x76939673975376929562635276916371973132a0961096b861a592a390a39873a2735273a653635260527632862132a0a9409740914086b987a390a39873a2738273527381732173a073a37170319610) = box27686_22_gram547_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x76939673975376929562635276916371973132a0961096b861a592a390a39873a2735273a653635260527632862132a0a9409740914086b987a390a39873a2738273527381732173a073a37170319610 box27686_22_gram547_run0_eq (box27686_22_gram547_run32_eq)

def box27686_22_gram547 : Tree 12 := .close 40 0x76939673975376929562635276916371973132a0961096b861a592a390a39873a2735273a653635260527632862132a0a9409740914086b987a390a39873a2738273527381732173a073a37170319610
private theorem box27686_22_gram547_checked : box27686_22_gram547.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram545_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram547_run (by decide +kernel)

def box27686_22_gram545 : Tree 12 := .split 24 0x605232a061a590a3a2735273a653635232a0a94090a3a273527332a0a94090a3a273a04132a0a94087a175a1a471a031 3 7 (-23055117899487) box27686_22_gram546 box27686_22_gram547
private theorem box27686_22_gram545_checked : box27686_22_gram545.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram544_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram545_run box27686_22_gram545_left_eq box27686_22_gram545_right_eq box27686_22_gram546_checked box27686_22_gram547_checked

private def box27686_22_gram548_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram544_right.bind (run row27686Orientation.signs 26 0x529696a5a69395735273a65395626352537196a092a032a0a940a67575a371a390a3a983a2735273605275a1a471a3716371a031))).map Grid.toRows)
private def box27686_22_gram548_run0 : Option (Grid 12) := box27686_22_gram548_run0Rows.map Grid.ofRows
private theorem box27686_22_gram548_run0_eq : (box27686_22_gram544_right.bind (run row27686Orientation.signs 26 0x529696a5a69395735273a65395626352537196a092a032a0a940a67575a371a390a3a983a2735273605275a1a471a3716371a031)) = box27686_22_gram548_run0 := by decide +kernel

private theorem box27686_22_gram548_run : box27686_22_gram544_right.bind (run row27686Orientation.signs 26 0x529696a5a69395735273a65395626352537196a092a032a0a940a67575a371a390a3a983a2735273605275a1a471a3716371a031) = box27686_22_gram548_run0 :=
  box27686_22_gram548_run0_eq

def box27686_22_gram548 : Tree 12 := .close 26 0x529696a5a69395735273a65395626352537196a092a032a0a940a67575a371a390a3a983a2735273605275a1a471a3716371a031
private theorem box27686_22_gram548_checked : box27686_22_gram548.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram544_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram548_run (by decide +kernel)

def box27686_22_gram544 : Tree 12 := .split 26 0x32a0974090a397415041a03150314031a9409840914087a380a38493a2735273a073914375a1a4718471a3715371437170313210 1 10 (150992513048507) box27686_22_gram545 box27686_22_gram548
private theorem box27686_22_gram544_checked : box27686_22_gram544.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram543_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram544_run box27686_22_gram544_left_eq box27686_22_gram544_right_eq box27686_22_gram545_checked box27686_22_gram548_checked

private def box27686_22_gram549_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram543_right.bind (run row27686Orientation.signs 32 0x90656094957490a3a95397536492956264719261423176216021645021309610321061a576a392a390a3a693a273527321736352605297415041a940914021309610321042a761a590a352732173a65363526052a47154716371a0315031403132a0a9402130321075a352a3a2735273a1732173a0739143a471a37153714371703121303210))).map Grid.toRows)
private def box27686_22_gram549_run0 : Option (Grid 12) := box27686_22_gram549_run0Rows.map Grid.ofRows
private theorem box27686_22_gram549_run0_eq : (box27686_22_gram543_right.bind (run row27686Orientation.signs 32 0x90656094957490a3a95397536492956264719261423176216021645021309610321061a576a392a390a3a693a273527321736352605297415041a940914021309610321042a761a590a352732173a65363526052a47154716371a0315031403132a0a9402130321075a352a3a2735273a1732173a0739143a471a37153714371703121303210)) = box27686_22_gram549_run0 := by decide +kernel

private def box27686_22_gram549_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram549_run0.bind (run row27686Orientation.signs 32 0x90656094957490a3a95397536492956264719261423176216021645021309610321061a576a392a390a3a693a273527321736352605297415041a940914021309610321042a7))).map Grid.toRows)
private def box27686_22_gram549_run32 : Option (Grid 12) := box27686_22_gram549_run32Rows.map Grid.ofRows
private theorem box27686_22_gram549_run32_eq : (box27686_22_gram549_run0.bind (run row27686Orientation.signs 32 0x90656094957490a3a95397536492956264719261423176216021645021309610321061a576a392a390a3a693a273527321736352605297415041a940914021309610321042a7)) = box27686_22_gram549_run32 := by decide +kernel

private def box27686_22_gram549_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram549_run32.bind (run row27686Orientation.signs 3 0x906560949574))).map Grid.toRows)
private def box27686_22_gram549_run64 : Option (Grid 12) := box27686_22_gram549_run64Rows.map Grid.ofRows
private theorem box27686_22_gram549_run64_eq : (box27686_22_gram549_run32.bind (run row27686Orientation.signs 3 0x906560949574)) = box27686_22_gram549_run64 := by decide +kernel

private theorem box27686_22_gram549_run : box27686_22_gram543_right.bind (run row27686Orientation.signs 67 0x90656094957490a3a95397536492956264719261423176216021645021309610321061a576a392a390a3a693a273527321736352605297415041a940914021309610321042a761a590a352732173a65363526052a47154716371a0315031403132a0a9402130321075a352a3a2735273a1732173a0739143a471a37153714371703121303210) = box27686_22_gram549_run64 :=
  run_from_eq row27686Orientation.signs 32 35 0x90656094957490a3a95397536492956264719261423176216021645021309610321061a576a392a390a3a693a273527321736352605297415041a940914021309610321042a761a590a352732173a65363526052a47154716371a0315031403132a0a9402130321075a352a3a2735273a1732173a0739143a471a37153714371703121303210 box27686_22_gram549_run0_eq (run_from_eq row27686Orientation.signs 32 3 0x90656094957490a3a95397536492956264719261423176216021645021309610321061a576a392a390a3a693a273527321736352605297415041a940914021309610321042a7 box27686_22_gram549_run32_eq (box27686_22_gram549_run64_eq))

def box27686_22_gram549 : Tree 12 := .close 67 0x90656094957490a3a95397536492956264719261423176216021645021309610321061a576a392a390a3a693a273527321736352605297415041a940914021309610321042a761a590a352732173a65363526052a47154716371a0315031403132a0a9402130321075a352a3a2735273a1732173a0739143a471a37153714371703121303210
private theorem box27686_22_gram549_checked : box27686_22_gram549.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram543_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram549_run (by decide +kernel)

def box27686_22_gram543 : Tree 12 := .split 33 0x21732130632032102173605264512130321050312130321052732173985395438571547153718431a031403132a0213087a375a3a273a073a3715371437170313270 1 7 (-82539853424831) box27686_22_gram544 box27686_22_gram549
private theorem box27686_22_gram543_checked : box27686_22_gram543.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram542_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram543_run box27686_22_gram543_left_eq box27686_22_gram543_right_eq box27686_22_gram544_checked box27686_22_gram549_checked

private def box27686_22_gram550_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram542_right.bind (run row27686Orientation.signs 3 0x213087a32173))).map Grid.toRows)
private def box27686_22_gram550_run0 : Option (Grid 12) := box27686_22_gram550_run0Rows.map Grid.ofRows
private theorem box27686_22_gram550_run0_eq : (box27686_22_gram542_right.bind (run row27686Orientation.signs 3 0x213087a32173)) = box27686_22_gram550_run0 := by decide +kernel

private theorem box27686_22_gram550_run : box27686_22_gram542_right.bind (run row27686Orientation.signs 3 0x213087a32173) = box27686_22_gram550_run0 :=
  box27686_22_gram550_run0_eq

private def box27686_22_gram550_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram550_run0 0 0 1 7 (-82539853424831) false).map Grid.toRows)
private def box27686_22_gram550_left : Option (Grid 12) := box27686_22_gram550_leftRows.map Grid.ofRows
private theorem box27686_22_gram550_left_eq : splitChild? row27686Orientation.signs box27686_22_gram550_run0 0 0 1 7 (-82539853424831) false = box27686_22_gram550_left := by decide +kernel

private def box27686_22_gram550_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram550_run0 0 0 1 7 (-82539853424831) true).map Grid.toRows)
private def box27686_22_gram550_right : Option (Grid 12) := box27686_22_gram550_rightRows.map Grid.ofRows
private theorem box27686_22_gram550_right_eq : splitChild? row27686Orientation.signs box27686_22_gram550_run0 0 0 1 7 (-82539853424831) true = box27686_22_gram550_right := by decide +kernel

private def box27686_22_gram551_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram550_left.bind (run row27686Orientation.signs 21 0x6320605284714031327087a384935273a073507398539543914375a185715471a3715371437170313210))).map Grid.toRows)
private def box27686_22_gram551_run0 : Option (Grid 12) := box27686_22_gram551_run0Rows.map Grid.ofRows
private theorem box27686_22_gram551_run0_eq : (box27686_22_gram550_left.bind (run row27686Orientation.signs 21 0x6320605284714031327087a384935273a073507398539543914375a185715471a3715371437170313210)) = box27686_22_gram551_run0 := by decide +kernel

private theorem box27686_22_gram551_run : box27686_22_gram550_left.bind (run row27686Orientation.signs 21 0x6320605284714031327087a384935273a073507398539543914375a185715471a3715371437170313210) = box27686_22_gram551_run0 :=
  box27686_22_gram551_run0_eq

private def box27686_22_gram551_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram551_run0 0 0 1 10 (150992513048507) false).map Grid.toRows)
private def box27686_22_gram551_left : Option (Grid 12) := box27686_22_gram551_leftRows.map Grid.ofRows
private theorem box27686_22_gram551_left_eq : splitChild? row27686Orientation.signs box27686_22_gram551_run0 0 0 1 10 (150992513048507) false = box27686_22_gram551_left := by decide +kernel

private def box27686_22_gram551_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram551_run0 0 0 1 10 (150992513048507) true).map Grid.toRows)
private def box27686_22_gram551_right : Option (Grid 12) := box27686_22_gram551_rightRows.map Grid.ofRows
private theorem box27686_22_gram551_right_eq : splitChild? row27686Orientation.signs box27686_22_gram551_run0 0 0 1 10 (150992513048507) true = box27686_22_gram551_right := by decide +kernel

private def box27686_22_gram552_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram551_left.bind (run row27686Orientation.signs 11 0xa94090a3a0515041a94090a35471a041a94075a1a471))).map Grid.toRows)
private def box27686_22_gram552_run0 : Option (Grid 12) := box27686_22_gram552_run0Rows.map Grid.ofRows
private theorem box27686_22_gram552_run0_eq : (box27686_22_gram551_left.bind (run row27686Orientation.signs 11 0xa94090a3a0515041a94090a35471a041a94075a1a471)) = box27686_22_gram552_run0 := by decide +kernel

private theorem box27686_22_gram552_run : box27686_22_gram551_left.bind (run row27686Orientation.signs 11 0xa94090a3a0515041a94090a35471a041a94075a1a471) = box27686_22_gram552_run0 :=
  box27686_22_gram552_run0_eq

private def box27686_22_gram552_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram552_run0 0 0 3 7 (-11204271029347) false).map Grid.toRows)
private def box27686_22_gram552_left : Option (Grid 12) := box27686_22_gram552_leftRows.map Grid.ofRows
private theorem box27686_22_gram552_left_eq : splitChild? row27686Orientation.signs box27686_22_gram552_run0 0 0 3 7 (-11204271029347) false = box27686_22_gram552_left := by decide +kernel

private def box27686_22_gram552_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram552_run0 0 0 3 7 (-11204271029347) true).map Grid.toRows)
private def box27686_22_gram552_right : Option (Grid 12) := box27686_22_gram552_rightRows.map Grid.ofRows
private theorem box27686_22_gram552_right_eq : splitChild? row27686Orientation.signs box27686_22_gram552_run0 0 0 3 7 (-11204271029347) true = box27686_22_gram552_right := by decide +kernel

private def box27686_22_gram553_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram552_left.bind (run row27686Orientation.signs 32 0x529696a5a675a693956263526371a690a940961096b86052862132a086b961a592a398739573a2738273527381732173a653635287a19610321061a590a3527381732173a653635260525371a051503140313270a9409840974097a387a375a390a384935273a073807350739143a3715371437170313270))).map Grid.toRows)
private def box27686_22_gram553_run0 : Option (Grid 12) := box27686_22_gram553_run0Rows.map Grid.ofRows
private theorem box27686_22_gram553_run0_eq : (box27686_22_gram552_left.bind (run row27686Orientation.signs 32 0x529696a5a675a693956263526371a690a940961096b86052862132a086b961a592a398739573a2738273527381732173a653635287a19610321061a590a3527381732173a653635260525371a051503140313270a9409840974097a387a375a390a384935273a073807350739143a3715371437170313270)) = box27686_22_gram553_run0 := by decide +kernel

private def box27686_22_gram553_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram553_run0.bind (run row27686Orientation.signs 28 0x529696a5a675a693956263526371a690a940961096b86052862132a086b961a592a398739573a2738273527381732173a653635287a19610))).map Grid.toRows)
private def box27686_22_gram553_run32 : Option (Grid 12) := box27686_22_gram553_run32Rows.map Grid.ofRows
private theorem box27686_22_gram553_run32_eq : (box27686_22_gram553_run0.bind (run row27686Orientation.signs 28 0x529696a5a675a693956263526371a690a940961096b86052862132a086b961a592a398739573a2738273527381732173a653635287a19610)) = box27686_22_gram553_run32 := by decide +kernel

private theorem box27686_22_gram553_run : box27686_22_gram552_left.bind (run row27686Orientation.signs 60 0x529696a5a675a693956263526371a690a940961096b86052862132a086b961a592a398739573a2738273527381732173a653635287a19610321061a590a3527381732173a653635260525371a051503140313270a9409840974097a387a375a390a384935273a073807350739143a3715371437170313270) = box27686_22_gram553_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0x529696a5a675a693956263526371a690a940961096b86052862132a086b961a592a398739573a2738273527381732173a653635287a19610321061a590a3527381732173a653635260525371a051503140313270a9409840974097a387a375a390a384935273a073807350739143a3715371437170313270 box27686_22_gram553_run0_eq (box27686_22_gram553_run32_eq)

def box27686_22_gram553 : Tree 12 := .close 60 0x529696a5a675a693956263526371a690a940961096b86052862132a086b961a592a398739573a2738273527381732173a653635287a19610321061a590a3527381732173a653635260525371a051503140313270a9409840974097a387a375a390a384935273a073807350739143a3715371437170313270
private theorem box27686_22_gram553_checked : box27686_22_gram553.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram552_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram553_run (by decide +kernel)

private def box27686_22_gram554_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram552_right.bind (run row27686Orientation.signs 32 0x529696a5a693956296b8862186b996b861a5a6218621961086b996b861a592a390a39573817387a16371a6218621a940961086b961a590a38173a621a940961061a590a3605287a182a1a0515031a62161a59873a27382735273817321735073a65363523270a9409840974097a387a375a390a35273a0738073a371537170313270))).map Grid.toRows)
private def box27686_22_gram554_run0 : Option (Grid 12) := box27686_22_gram554_run0Rows.map Grid.ofRows
private theorem box27686_22_gram554_run0_eq : (box27686_22_gram552_right.bind (run row27686Orientation.signs 32 0x529696a5a693956296b8862186b996b861a5a6218621961086b996b861a592a390a39573817387a16371a6218621a940961086b961a590a38173a621a940961061a590a3605287a182a1a0515031a62161a59873a27382735273817321735073a65363523270a9409840974097a387a375a390a35273a0738073a371537170313270)) = box27686_22_gram554_run0 := by decide +kernel

private def box27686_22_gram554_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram554_run0.bind (run row27686Orientation.signs 32 0x529696a5a693956296b8862186b996b861a5a6218621961086b996b861a592a390a39573817387a16371a6218621a940961086b961a590a38173a621a940961061a5))).map Grid.toRows)
private def box27686_22_gram554_run32 : Option (Grid 12) := box27686_22_gram554_run32Rows.map Grid.ofRows
private theorem box27686_22_gram554_run32_eq : (box27686_22_gram554_run0.bind (run row27686Orientation.signs 32 0x529696a5a693956296b8862186b996b861a5a6218621961086b996b861a592a390a39573817387a16371a6218621a940961086b961a590a38173a621a940961061a5)) = box27686_22_gram554_run32 := by decide +kernel

private def box27686_22_gram554_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram554_run32.bind (run row27686Orientation.signs 1 0x5296))).map Grid.toRows)
private def box27686_22_gram554_run64 : Option (Grid 12) := box27686_22_gram554_run64Rows.map Grid.ofRows
private theorem box27686_22_gram554_run64_eq : (box27686_22_gram554_run32.bind (run row27686Orientation.signs 1 0x5296)) = box27686_22_gram554_run64 := by decide +kernel

private theorem box27686_22_gram554_run : box27686_22_gram552_right.bind (run row27686Orientation.signs 65 0x529696a5a693956296b8862186b996b861a5a6218621961086b996b861a592a390a39573817387a16371a6218621a940961086b961a590a38173a621a940961061a590a3605287a182a1a0515031a62161a59873a27382735273817321735073a65363523270a9409840974097a387a375a390a35273a0738073a371537170313270) = box27686_22_gram554_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0x529696a5a693956296b8862186b996b861a5a6218621961086b996b861a592a390a39573817387a16371a6218621a940961086b961a590a38173a621a940961061a590a3605287a182a1a0515031a62161a59873a27382735273817321735073a65363523270a9409840974097a387a375a390a35273a0738073a371537170313270 box27686_22_gram554_run0_eq (run_from_eq row27686Orientation.signs 32 1 0x529696a5a693956296b8862186b996b861a5a6218621961086b996b861a592a390a39573817387a16371a6218621a940961086b961a590a38173a621a940961061a5 box27686_22_gram554_run32_eq (box27686_22_gram554_run64_eq))

def box27686_22_gram554 : Tree 12 := .close 65 0x529696a5a693956296b8862186b996b861a5a6218621961086b996b861a592a390a39573817387a16371a6218621a940961086b961a590a38173a621a940961061a590a3605287a182a1a0515031a62161a59873a27382735273817321735073a65363523270a9409840974097a387a375a390a35273a0738073a371537170313270
private theorem box27686_22_gram554_checked : box27686_22_gram554.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram552_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram554_run (by decide +kernel)

def box27686_22_gram552 : Tree 12 := .split 11 0xa94090a3a0515041a94090a35471a041a94075a1a471 3 7 (-11204271029347) box27686_22_gram553 box27686_22_gram554
private theorem box27686_22_gram552_checked : box27686_22_gram552.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram551_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram552_run box27686_22_gram552_left_eq box27686_22_gram552_right_eq box27686_22_gram553_checked box27686_22_gram554_checked

private def box27686_22_gram555_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram551_right.bind (run row27686Orientation.signs 32 0x529696a59574a693a953975395629652635296a032a0a67592a390a3a2735273a6539562635260527632547192a032a0a940954075a392a390a350a3a273527363525371a03132a0a940a273527375a154a1a471a371a031))).map Grid.toRows)
private def box27686_22_gram555_run0 : Option (Grid 12) := box27686_22_gram555_run0Rows.map Grid.ofRows
private theorem box27686_22_gram555_run0_eq : (box27686_22_gram551_right.bind (run row27686Orientation.signs 32 0x529696a59574a693a953975395629652635296a032a0a67592a390a3a2735273a6539562635260527632547192a032a0a940954075a392a390a350a3a273527363525371a03132a0a940a273527375a154a1a471a371a031)) = box27686_22_gram555_run0 := by decide +kernel

private def box27686_22_gram555_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram555_run0.bind (run row27686Orientation.signs 12 0x529696a59574a693a953975395629652635296a032a0a675))).map Grid.toRows)
private def box27686_22_gram555_run32 : Option (Grid 12) := box27686_22_gram555_run32Rows.map Grid.ofRows
private theorem box27686_22_gram555_run32_eq : (box27686_22_gram555_run0.bind (run row27686Orientation.signs 12 0x529696a59574a693a953975395629652635296a032a0a675)) = box27686_22_gram555_run32 := by decide +kernel

private theorem box27686_22_gram555_run : box27686_22_gram551_right.bind (run row27686Orientation.signs 44 0x529696a59574a693a953975395629652635296a032a0a67592a390a3a2735273a6539562635260527632547192a032a0a940954075a392a390a350a3a273527363525371a03132a0a940a273527375a154a1a471a371a031) = box27686_22_gram555_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x529696a59574a693a953975395629652635296a032a0a67592a390a3a2735273a6539562635260527632547192a032a0a940954075a392a390a350a3a273527363525371a03132a0a940a273527375a154a1a471a371a031 box27686_22_gram555_run0_eq (box27686_22_gram555_run32_eq)

def box27686_22_gram555 : Tree 12 := .close 44 0x529696a59574a693a953975395629652635296a032a0a67592a390a3a2735273a6539562635260527632547192a032a0a940954075a392a390a350a3a273527363525371a03132a0a940a273527375a154a1a471a371a031
private theorem box27686_22_gram555_checked : box27686_22_gram555.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram551_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram555_run (by decide +kernel)

def box27686_22_gram551 : Tree 12 := .split 21 0x6320605284714031327087a384935273a073507398539543914375a185715471a3715371437170313210 1 10 (150992513048507) box27686_22_gram552 box27686_22_gram555
private theorem box27686_22_gram551_checked : box27686_22_gram551.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram550_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram551_run box27686_22_gram551_left_eq box27686_22_gram551_right_eq box27686_22_gram552_checked box27686_22_gram555_checked

private def box27686_22_gram556_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram550_right.bind (run row27686Orientation.signs 32 0x217363522130321052732173a9402130321090a384932173a9409840213032108493217398402130321090a384932173a94098402130321090a380a38493217380739853954387a18571a47184715471a0315031403132a0a94021306320321087a375a38473a273a1732173a0739143a471a3715371437170313210))).map Grid.toRows)
private def box27686_22_gram556_run0 : Option (Grid 12) := box27686_22_gram556_run0Rows.map Grid.ofRows
private theorem box27686_22_gram556_run0_eq : (box27686_22_gram550_right.bind (run row27686Orientation.signs 32 0x217363522130321052732173a9402130321090a384932173a9409840213032108493217398402130321090a384932173a94098402130321090a380a38493217380739853954387a18571a47184715471a0315031403132a0a94021306320321087a375a38473a273a1732173a0739143a471a3715371437170313210)) = box27686_22_gram556_run0 := by decide +kernel

private def box27686_22_gram556_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram556_run0.bind (run row27686Orientation.signs 30 0x217363522130321052732173a9402130321090a384932173a9409840213032108493217398402130321090a384932173a94098402130321090a380a3))).map Grid.toRows)
private def box27686_22_gram556_run32 : Option (Grid 12) := box27686_22_gram556_run32Rows.map Grid.ofRows
private theorem box27686_22_gram556_run32_eq : (box27686_22_gram556_run0.bind (run row27686Orientation.signs 30 0x217363522130321052732173a9402130321090a384932173a9409840213032108493217398402130321090a384932173a94098402130321090a380a3)) = box27686_22_gram556_run32 := by decide +kernel

private theorem box27686_22_gram556_run : box27686_22_gram550_right.bind (run row27686Orientation.signs 62 0x217363522130321052732173a9402130321090a384932173a9409840213032108493217398402130321090a384932173a94098402130321090a380a38493217380739853954387a18571a47184715471a0315031403132a0a94021306320321087a375a38473a273a1732173a0739143a471a3715371437170313210) = box27686_22_gram556_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0x217363522130321052732173a9402130321090a384932173a9409840213032108493217398402130321090a384932173a94098402130321090a380a38493217380739853954387a18571a47184715471a0315031403132a0a94021306320321087a375a38473a273a1732173a0739143a471a3715371437170313210 box27686_22_gram556_run0_eq (box27686_22_gram556_run32_eq)

private def box27686_22_gram556_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram556_run32 0 0 1 10 (150328992441181) false).map Grid.toRows)
private def box27686_22_gram556_left : Option (Grid 12) := box27686_22_gram556_leftRows.map Grid.ofRows
private theorem box27686_22_gram556_left_eq : splitChild? row27686Orientation.signs box27686_22_gram556_run32 0 0 1 10 (150328992441181) false = box27686_22_gram556_left := by decide +kernel

private def box27686_22_gram556_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram556_run32 0 0 1 10 (150328992441181) true).map Grid.toRows)
private def box27686_22_gram556_right : Option (Grid 12) := box27686_22_gram556_rightRows.map Grid.ofRows
private theorem box27686_22_gram556_right_eq : splitChild? row27686Orientation.signs box27686_22_gram556_run32 0 0 1 10 (150328992441181) true = box27686_22_gram556_right := by decide +kernel

private def box27686_22_gram557_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram556_left.bind (run row27686Orientation.signs 32 0x529696a59574a6935273a9539753956296526352954096b898b692a390a395628621a940984021309610321086b961a596a392a390a3a6938493a273827352732173507363526052547163717051a940984021309610321061a5a67590a380a35273217380735073a6536052763287a175a1a471a03121303210))).map Grid.toRows)
private def box27686_22_gram557_run0 : Option (Grid 12) := box27686_22_gram557_run0Rows.map Grid.ofRows
private theorem box27686_22_gram557_run0_eq : (box27686_22_gram556_left.bind (run row27686Orientation.signs 32 0x529696a59574a6935273a9539753956296526352954096b898b692a390a395628621a940984021309610321086b961a596a392a390a3a6938493a273827352732173507363526052547163717051a940984021309610321061a5a67590a380a35273217380735073a6536052763287a175a1a471a03121303210)) = box27686_22_gram557_run0 := by decide +kernel

private def box27686_22_gram557_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram557_run0.bind (run row27686Orientation.signs 29 0x529696a59574a6935273a9539753956296526352954096b898b692a390a395628621a940984021309610321086b961a596a392a390a3a6938493))).map Grid.toRows)
private def box27686_22_gram557_run32 : Option (Grid 12) := box27686_22_gram557_run32Rows.map Grid.ofRows
private theorem box27686_22_gram557_run32_eq : (box27686_22_gram557_run0.bind (run row27686Orientation.signs 29 0x529696a59574a6935273a9539753956296526352954096b898b692a390a395628621a940984021309610321086b961a596a392a390a3a6938493)) = box27686_22_gram557_run32 := by decide +kernel

private theorem box27686_22_gram557_run : box27686_22_gram556_left.bind (run row27686Orientation.signs 61 0x529696a59574a6935273a9539753956296526352954096b898b692a390a395628621a940984021309610321086b961a596a392a390a3a6938493a273827352732173507363526052547163717051a940984021309610321061a5a67590a380a35273217380735073a6536052763287a175a1a471a03121303210) = box27686_22_gram557_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x529696a59574a6935273a9539753956296526352954096b898b692a390a395628621a940984021309610321086b961a596a392a390a3a6938493a273827352732173507363526052547163717051a940984021309610321061a5a67590a380a35273217380735073a6536052763287a175a1a471a03121303210 box27686_22_gram557_run0_eq (box27686_22_gram557_run32_eq)

def box27686_22_gram557 : Tree 12 := .close 61 0x529696a59574a6935273a9539753956296526352954096b898b692a390a395628621a940984021309610321086b961a596a392a390a3a6938493a273827352732173507363526052547163717051a940984021309610321061a5a67590a380a35273217380735073a6536052763287a175a1a471a03121303210
private theorem box27686_22_gram557_checked : box27686_22_gram557.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram556_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram557_run (by decide +kernel)

private def box27686_22_gram558_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram556_right.bind (run row27686Orientation.signs 32 0x90655094957490a35493a073a953975360a29562965260525471a37153714371a031703196a092a0a690a9409540a675957497a375a352a371a390a350a3a27352736052a471a371a031))).map Grid.toRows)
private def box27686_22_gram558_run0 : Option (Grid 12) := box27686_22_gram558_run0Rows.map Grid.ofRows
private theorem box27686_22_gram558_run0_eq : (box27686_22_gram556_right.bind (run row27686Orientation.signs 32 0x90655094957490a35493a073a953975360a29562965260525471a37153714371a031703196a092a0a690a9409540a675957497a375a352a371a390a350a3a27352736052a471a371a031)) = box27686_22_gram558_run0 := by decide +kernel

private def box27686_22_gram558_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram558_run0.bind (run row27686Orientation.signs 5 0x90655094957490a35493))).map Grid.toRows)
private def box27686_22_gram558_run32 : Option (Grid 12) := box27686_22_gram558_run32Rows.map Grid.ofRows
private theorem box27686_22_gram558_run32_eq : (box27686_22_gram558_run0.bind (run row27686Orientation.signs 5 0x90655094957490a35493)) = box27686_22_gram558_run32 := by decide +kernel

private theorem box27686_22_gram558_run : box27686_22_gram556_right.bind (run row27686Orientation.signs 37 0x90655094957490a35493a073a953975360a29562965260525471a37153714371a031703196a092a0a690a9409540a675957497a375a352a371a390a350a3a27352736052a471a371a031) = box27686_22_gram558_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x90655094957490a35493a073a953975360a29562965260525471a37153714371a031703196a092a0a690a9409540a675957497a375a352a371a390a350a3a27352736052a471a371a031 box27686_22_gram558_run0_eq (box27686_22_gram558_run32_eq)

def box27686_22_gram558 : Tree 12 := .close 37 0x90655094957490a35493a073a953975360a29562965260525471a37153714371a031703196a092a0a690a9409540a675957497a375a352a371a390a350a3a27352736052a471a371a031
private theorem box27686_22_gram558_checked : box27686_22_gram558.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram556_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram558_run (by decide +kernel)

def box27686_22_gram556 : Tree 12 := .split 62 0x217363522130321052732173a9402130321090a384932173a9409840213032108493217398402130321090a384932173a94098402130321090a380a38493217380739853954387a18571a47184715471a0315031403132a0a94021306320321087a375a38473a273a1732173a0739143a471a3715371437170313210 1 10 (150328992441181) box27686_22_gram557 box27686_22_gram558
private theorem box27686_22_gram556_checked : box27686_22_gram556.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram550_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram556_run box27686_22_gram556_left_eq box27686_22_gram556_right_eq box27686_22_gram557_checked box27686_22_gram558_checked

def box27686_22_gram550 : Tree 12 := .split 3 0x213087a32173 1 7 (-82539853424831) box27686_22_gram551 box27686_22_gram556
private theorem box27686_22_gram550_checked : box27686_22_gram550.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram542_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram550_run box27686_22_gram550_left_eq box27686_22_gram550_right_eq box27686_22_gram551_checked box27686_22_gram556_checked

def box27686_22_gram542 : Tree 12 := .split 1 0x75a1 3 7 (-17129694464417) box27686_22_gram543 box27686_22_gram550
theorem box27686_22_gram542_checked : box27686_22_gram542.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram506_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram542_run box27686_22_gram542_left_eq box27686_22_gram542_right_eq box27686_22_gram543_checked box27686_22_gram550_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
