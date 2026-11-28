module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17479Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17479Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17479 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17479_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17479Pattern row17479Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box17479_8_start : Option (Grid 12) := box17479_8_startRows.map Grid.ofRows
private theorem box17479_8_start_eq : (some (angleStart row17479Pattern row17479Cuts (206743370393976, 207112806300908))) = box17479_8_start := by decide +kernel

private def box17479_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_8_start.bind (run row17479Orientation.signs 4 0x4031a87542535082))).map Grid.toRows)
private def box17479_8_gram0_run0 : Option (Grid 12) := box17479_8_gram0_run0Rows.map Grid.ofRows
private theorem box17479_8_gram0_run0_eq : (box17479_8_start.bind (run row17479Orientation.signs 4 0x4031a87542535082)) = box17479_8_gram0_run0 := by decide +kernel

private theorem box17479_8_gram0_run : box17479_8_start.bind (run row17479Orientation.signs 4 0x4031a87542535082) = box17479_8_gram0_run0 :=
  box17479_8_gram0_run0_eq

private def box17479_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_8_gram0_run0 0 0 1 5 (116833522949415) false).map Grid.toRows)
private def box17479_8_gram0_left : Option (Grid 12) := box17479_8_gram0_leftRows.map Grid.ofRows
private theorem box17479_8_gram0_left_eq : splitChild? row17479Orientation.signs box17479_8_gram0_run0 0 0 1 5 (116833522949415) false = box17479_8_gram0_left := by decide +kernel

private def box17479_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_8_gram0_run0 0 0 1 5 (116833522949415) true).map Grid.toRows)
private def box17479_8_gram0_right : Option (Grid 12) := box17479_8_gram0_rightRows.map Grid.ofRows
private theorem box17479_8_gram0_right_eq : splitChild? row17479Orientation.signs box17479_8_gram0_run0 0 0 1 5 (116833522949415) true = box17479_8_gram0_right := by decide +kernel

private theorem box17479_8_gram1_run : box17479_8_gram0_left.bind (run row17479Orientation.signs 0 0x0) = box17479_8_gram0_left :=
  run_from_zero row17479Orientation.signs 0 box17479_8_gram0_left

private def box17479_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_8_gram0_left 0 0 0 5 (115467011413866) false).map Grid.toRows)
private def box17479_8_gram1_left : Option (Grid 12) := box17479_8_gram1_leftRows.map Grid.ofRows
private theorem box17479_8_gram1_left_eq : splitChild? row17479Orientation.signs box17479_8_gram0_left 0 0 0 5 (115467011413866) false = box17479_8_gram1_left := by decide +kernel

private def box17479_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_8_gram0_left 0 0 0 5 (115467011413866) true).map Grid.toRows)
private def box17479_8_gram1_right : Option (Grid 12) := box17479_8_gram1_rightRows.map Grid.ofRows
private theorem box17479_8_gram1_right_eq : splitChild? row17479Orientation.signs box17479_8_gram0_left 0 0 0 5 (115467011413866) true = box17479_8_gram1_right := by decide +kernel

private theorem box17479_8_gram2_run : box17479_8_gram1_left.bind (run row17479Orientation.signs 0 0x0) = box17479_8_gram1_left :=
  run_from_zero row17479Orientation.signs 0 box17479_8_gram1_left

private def box17479_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_8_gram1_left 0 0 1 5 (71693881273668) false).map Grid.toRows)
private def box17479_8_gram2_left : Option (Grid 12) := box17479_8_gram2_leftRows.map Grid.ofRows
private theorem box17479_8_gram2_left_eq : splitChild? row17479Orientation.signs box17479_8_gram1_left 0 0 1 5 (71693881273668) false = box17479_8_gram2_left := by decide +kernel

private def box17479_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_8_gram1_left 0 0 1 5 (71693881273668) true).map Grid.toRows)
private def box17479_8_gram2_right : Option (Grid 12) := box17479_8_gram2_rightRows.map Grid.ofRows
private theorem box17479_8_gram2_right_eq : splitChild? row17479Orientation.signs box17479_8_gram1_left 0 0 1 5 (71693881273668) true = box17479_8_gram2_right := by decide +kernel

private def box17479_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_8_gram2_left.bind (run row17479Orientation.signs 16 0xa5909560a5b495b4b9a4a051ba41b5419460a1b451b4b154a154b581ba514051))).map Grid.toRows)
private def box17479_8_gram3_run0 : Option (Grid 12) := box17479_8_gram3_run0Rows.map Grid.ofRows
private theorem box17479_8_gram3_run0_eq : (box17479_8_gram2_left.bind (run row17479Orientation.signs 16 0xa5909560a5b495b4b9a4a051ba41b5419460a1b451b4b154a154b581ba514051)) = box17479_8_gram3_run0 := by decide +kernel

private theorem box17479_8_gram3_run : box17479_8_gram2_left.bind (run row17479Orientation.signs 16 0xa5909560a5b495b4b9a4a051ba41b5419460a1b451b4b154a154b581ba514051) = box17479_8_gram3_run0 :=
  box17479_8_gram3_run0_eq

def box17479_8_gram3 : Tree 12 := .close 16 0xa5909560a5b495b4b9a4a051ba41b5419460a1b451b4b154a154b581ba514051
private theorem box17479_8_gram3_checked : box17479_8_gram3.checkToFrom row17479Orientation.signs (fun _ => false) box17479_8_gram2_left = true :=
  Tree.checkToFrom_close_eq box17479_8_gram3_run (by decide +kernel)

private theorem box17479_8_gram4_run : box17479_8_gram2_right.bind (run row17479Orientation.signs 0 0x0) = box17479_8_gram2_right :=
  run_from_zero row17479Orientation.signs 0 box17479_8_gram2_right

private def box17479_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_8_gram2_right 0 0 0 5 (71010625505894) false).map Grid.toRows)
private def box17479_8_gram4_left : Option (Grid 12) := box17479_8_gram4_leftRows.map Grid.ofRows
private theorem box17479_8_gram4_left_eq : splitChild? row17479Orientation.signs box17479_8_gram2_right 0 0 0 5 (71010625505894) false = box17479_8_gram4_left := by decide +kernel

private def box17479_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_8_gram2_right 0 0 0 5 (71010625505894) true).map Grid.toRows)
private def box17479_8_gram4_right : Option (Grid 12) := box17479_8_gram4_rightRows.map Grid.ofRows
private theorem box17479_8_gram4_right_eq : splitChild? row17479Orientation.signs box17479_8_gram2_right 0 0 0 5 (71010625505894) true = box17479_8_gram4_right := by decide +kernel

private def box17479_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_8_gram4_left.bind (run row17479Orientation.signs 13 0x9265956295329231213053203210915021303210926595602150))).map Grid.toRows)
private def box17479_8_gram5_run0 : Option (Grid 12) := box17479_8_gram5_run0Rows.map Grid.ofRows
private theorem box17479_8_gram5_run0_eq : (box17479_8_gram4_left.bind (run row17479Orientation.signs 13 0x9265956295329231213053203210915021303210926595602150)) = box17479_8_gram5_run0 := by decide +kernel

private theorem box17479_8_gram5_run : box17479_8_gram4_left.bind (run row17479Orientation.signs 13 0x9265956295329231213053203210915021303210926595602150) = box17479_8_gram5_run0 :=
  box17479_8_gram5_run0_eq

def box17479_8_gram5 : Tree 12 := .close 13 0x9265956295329231213053203210915021303210926595602150
private theorem box17479_8_gram5_checked : box17479_8_gram5.checkToFrom row17479Orientation.signs (fun _ => false) box17479_8_gram4_left = true :=
  Tree.checkToFrom_close_eq box17479_8_gram5_run (by decide +kernel)

private def box17479_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_8_gram4_right.bind (run row17479Orientation.signs 11 0x7095a350915097a5a095956095a4a041946060524051))).map Grid.toRows)
private def box17479_8_gram6_run0 : Option (Grid 12) := box17479_8_gram6_run0Rows.map Grid.ofRows
private theorem box17479_8_gram6_run0_eq : (box17479_8_gram4_right.bind (run row17479Orientation.signs 11 0x7095a350915097a5a095956095a4a041946060524051)) = box17479_8_gram6_run0 := by decide +kernel

private theorem box17479_8_gram6_run : box17479_8_gram4_right.bind (run row17479Orientation.signs 11 0x7095a350915097a5a095956095a4a041946060524051) = box17479_8_gram6_run0 :=
  box17479_8_gram6_run0_eq

private def box17479_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_8_gram6_run0 0 0 1 5 (94263702111541) false).map Grid.toRows)
private def box17479_8_gram6_left : Option (Grid 12) := box17479_8_gram6_leftRows.map Grid.ofRows
private theorem box17479_8_gram6_left_eq : splitChild? row17479Orientation.signs box17479_8_gram6_run0 0 0 1 5 (94263702111541) false = box17479_8_gram6_left := by decide +kernel

private def box17479_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_8_gram6_run0 0 0 1 5 (94263702111541) true).map Grid.toRows)
private def box17479_8_gram6_right : Option (Grid 12) := box17479_8_gram6_rightRows.map Grid.ofRows
private theorem box17479_8_gram6_right_eq : splitChild? row17479Orientation.signs box17479_8_gram6_run0 0 0 1 5 (94263702111541) true = box17479_8_gram6_right := by decide +kernel

private def box17479_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_8_gram6_left.bind (run row17479Orientation.signs 32 0x95b1b581b951b5419560b195b953b382b97190313240431053b8b9a797a59175a5b4b3a4b571b271ba519751b541403143103210b287a3957195b154a154b58142514051715021505310))).map Grid.toRows)
private def box17479_8_gram7_run0 : Option (Grid 12) := box17479_8_gram7_run0Rows.map Grid.ofRows
private theorem box17479_8_gram7_run0_eq : (box17479_8_gram6_left.bind (run row17479Orientation.signs 32 0x95b1b581b951b5419560b195b953b382b97190313240431053b8b9a797a59175a5b4b3a4b571b271ba519751b541403143103210b287a3957195b154a154b58142514051715021505310)) = box17479_8_gram7_run0 := by decide +kernel

private def box17479_8_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_8_gram7_run0.bind (run row17479Orientation.signs 5 0x95b1b581b951b5419560))).map Grid.toRows)
private def box17479_8_gram7_run32 : Option (Grid 12) := box17479_8_gram7_run32Rows.map Grid.ofRows
private theorem box17479_8_gram7_run32_eq : (box17479_8_gram7_run0.bind (run row17479Orientation.signs 5 0x95b1b581b951b5419560)) = box17479_8_gram7_run32 := by decide +kernel

private theorem box17479_8_gram7_run : box17479_8_gram6_left.bind (run row17479Orientation.signs 37 0x95b1b581b951b5419560b195b953b382b97190313240431053b8b9a797a59175a5b4b3a4b571b271ba519751b541403143103210b287a3957195b154a154b58142514051715021505310) = box17479_8_gram7_run32 :=
  run_from_eq row17479Orientation.signs 32 5 0x95b1b581b951b5419560b195b953b382b97190313240431053b8b9a797a59175a5b4b3a4b571b271ba519751b541403143103210b287a3957195b154a154b58142514051715021505310 box17479_8_gram7_run0_eq (box17479_8_gram7_run32_eq)

def box17479_8_gram7 : Tree 12 := .close 37 0x95b1b581b951b5419560b195b953b382b97190313240431053b8b9a797a59175a5b4b3a4b571b271ba519751b541403143103210b287a3957195b154a154b58142514051715021505310
private theorem box17479_8_gram7_checked : box17479_8_gram7.checkToFrom row17479Orientation.signs (fun _ => false) box17479_8_gram6_left = true :=
  Tree.checkToFrom_close_eq box17479_8_gram7_run (by decide +kernel)

private def box17479_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_8_gram6_right.bind (run row17479Orientation.signs 14 0x213032106193a0434321634021303210425121304310321040512150))).map Grid.toRows)
private def box17479_8_gram8_run0 : Option (Grid 12) := box17479_8_gram8_run0Rows.map Grid.ofRows
private theorem box17479_8_gram8_run0_eq : (box17479_8_gram6_right.bind (run row17479Orientation.signs 14 0x213032106193a0434321634021303210425121304310321040512150)) = box17479_8_gram8_run0 := by decide +kernel

private theorem box17479_8_gram8_run : box17479_8_gram6_right.bind (run row17479Orientation.signs 14 0x213032106193a0434321634021303210425121304310321040512150) = box17479_8_gram8_run0 :=
  box17479_8_gram8_run0_eq

private def box17479_8_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_8_gram8_run0 0 0 0 5 (93238818459880) false).map Grid.toRows)
private def box17479_8_gram8_left : Option (Grid 12) := box17479_8_gram8_leftRows.map Grid.ofRows
private theorem box17479_8_gram8_left_eq : splitChild? row17479Orientation.signs box17479_8_gram8_run0 0 0 0 5 (93238818459880) false = box17479_8_gram8_left := by decide +kernel

private def box17479_8_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_8_gram8_run0 0 0 0 5 (93238818459880) true).map Grid.toRows)
private def box17479_8_gram8_right : Option (Grid 12) := box17479_8_gram8_rightRows.map Grid.ofRows
private theorem box17479_8_gram8_right_eq : splitChild? row17479Orientation.signs box17479_8_gram8_run0 0 0 0 5 (93238818459880) true = box17479_8_gram8_right := by decide +kernel

private def box17479_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_8_gram8_left.bind (run row17479Orientation.signs 32 0xa065a5b4b5a4ba54b5a3b583ba43b3a2ba92b982b382b942b571b27192314321a690a590956094606450a250213071203210b9a7a297b28797a5a3957195a095a07590759265985342536052956097509250715021505310))).map Grid.toRows)
private def box17479_8_gram9_run0 : Option (Grid 12) := box17479_8_gram9_run0Rows.map Grid.ofRows
private theorem box17479_8_gram9_run0_eq : (box17479_8_gram8_left.bind (run row17479Orientation.signs 32 0xa065a5b4b5a4ba54b5a3b583ba43b3a2ba92b982b382b942b571b27192314321a690a590956094606450a250213071203210b9a7a297b28797a5a3957195a095a07590759265985342536052956097509250715021505310)) = box17479_8_gram9_run0 := by decide +kernel

private def box17479_8_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_8_gram9_run0.bind (run row17479Orientation.signs 12 0xa065a5b4b5a4ba54b5a3b583ba43b3a2ba92b982b382b942))).map Grid.toRows)
private def box17479_8_gram9_run32 : Option (Grid 12) := box17479_8_gram9_run32Rows.map Grid.ofRows
private theorem box17479_8_gram9_run32_eq : (box17479_8_gram9_run0.bind (run row17479Orientation.signs 12 0xa065a5b4b5a4ba54b5a3b583ba43b3a2ba92b982b382b942)) = box17479_8_gram9_run32 := by decide +kernel

private theorem box17479_8_gram9_run : box17479_8_gram8_left.bind (run row17479Orientation.signs 44 0xa065a5b4b5a4ba54b5a3b583ba43b3a2ba92b982b382b942b571b27192314321a690a590956094606450a250213071203210b9a7a297b28797a5a3957195a095a07590759265985342536052956097509250715021505310) = box17479_8_gram9_run32 :=
  run_from_eq row17479Orientation.signs 32 12 0xa065a5b4b5a4ba54b5a3b583ba43b3a2ba92b982b382b942b571b27192314321a690a590956094606450a250213071203210b9a7a297b28797a5a3957195a095a07590759265985342536052956097509250715021505310 box17479_8_gram9_run0_eq (box17479_8_gram9_run32_eq)

def box17479_8_gram9 : Tree 12 := .close 44 0xa065a5b4b5a4ba54b5a3b583ba43b3a2ba92b982b382b942b571b27192314321a690a590956094606450a250213071203210b9a7a297b28797a5a3957195a095a07590759265985342536052956097509250715021505310
private theorem box17479_8_gram9_checked : box17479_8_gram9.checkToFrom row17479Orientation.signs (fun _ => false) box17479_8_gram8_left = true :=
  Tree.checkToFrom_close_eq box17479_8_gram9_run (by decide +kernel)

private def box17479_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_8_gram8_right.bind (run row17479Orientation.signs 32 0x50a7a0967095a075a6b4b6a47592b6a1b681ba5186a0a56095609750a6509250a8b797a5a195a0957095b685a17591759265a16461939053a143a83287b1b571ba51b6418721a69086909560645061506310a3957195a075806598539053a24361526052405195609750715021505310))).map Grid.toRows)
private def box17479_8_gram10_run0 : Option (Grid 12) := box17479_8_gram10_run0Rows.map Grid.ofRows
private theorem box17479_8_gram10_run0_eq : (box17479_8_gram8_right.bind (run row17479Orientation.signs 32 0x50a7a0967095a075a6b4b6a47592b6a1b681ba5186a0a56095609750a6509250a8b797a5a195a0957095b685a17591759265a16461939053a143a83287b1b571ba51b6418721a69086909560645061506310a3957195a075806598539053a24361526052405195609750715021505310)) = box17479_8_gram10_run0 := by decide +kernel

private def box17479_8_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_8_gram10_run0.bind (run row17479Orientation.signs 24 0x50a7a0967095a075a6b4b6a47592b6a1b681ba5186a0a56095609750a6509250a8b797a5a195a0957095b685a1759175))).map Grid.toRows)
private def box17479_8_gram10_run32 : Option (Grid 12) := box17479_8_gram10_run32Rows.map Grid.ofRows
private theorem box17479_8_gram10_run32_eq : (box17479_8_gram10_run0.bind (run row17479Orientation.signs 24 0x50a7a0967095a075a6b4b6a47592b6a1b681ba5186a0a56095609750a6509250a8b797a5a195a0957095b685a1759175)) = box17479_8_gram10_run32 := by decide +kernel

private theorem box17479_8_gram10_run : box17479_8_gram8_right.bind (run row17479Orientation.signs 56 0x50a7a0967095a075a6b4b6a47592b6a1b681ba5186a0a56095609750a6509250a8b797a5a195a0957095b685a17591759265a16461939053a143a83287b1b571ba51b6418721a69086909560645061506310a3957195a075806598539053a24361526052405195609750715021505310) = box17479_8_gram10_run32 :=
  run_from_eq row17479Orientation.signs 32 24 0x50a7a0967095a075a6b4b6a47592b6a1b681ba5186a0a56095609750a6509250a8b797a5a195a0957095b685a17591759265a16461939053a143a83287b1b571ba51b6418721a69086909560645061506310a3957195a075806598539053a24361526052405195609750715021505310 box17479_8_gram10_run0_eq (box17479_8_gram10_run32_eq)

def box17479_8_gram10 : Tree 12 := .close 56 0x50a7a0967095a075a6b4b6a47592b6a1b681ba5186a0a56095609750a6509250a8b797a5a195a0957095b685a17591759265a16461939053a143a83287b1b571ba51b6418721a69086909560645061506310a3957195a075806598539053a24361526052405195609750715021505310
private theorem box17479_8_gram10_checked : box17479_8_gram10.checkToFrom row17479Orientation.signs (fun _ => false) box17479_8_gram8_right = true :=
  Tree.checkToFrom_close_eq box17479_8_gram10_run (by decide +kernel)

def box17479_8_gram8 : Tree 12 := .split 14 0x213032106193a0434321634021303210425121304310321040512150 0 5 (93238818459880) box17479_8_gram9 box17479_8_gram10
private theorem box17479_8_gram8_checked : box17479_8_gram8.checkToFrom row17479Orientation.signs (fun _ => false) box17479_8_gram6_right = true :=
  Tree.checkToFrom_split_eq box17479_8_gram8_run box17479_8_gram8_left_eq box17479_8_gram8_right_eq box17479_8_gram9_checked box17479_8_gram10_checked

def box17479_8_gram6 : Tree 12 := .split 11 0x7095a350915097a5a095956095a4a041946060524051 1 5 (94263702111541) box17479_8_gram7 box17479_8_gram8
private theorem box17479_8_gram6_checked : box17479_8_gram6.checkToFrom row17479Orientation.signs (fun _ => false) box17479_8_gram4_right = true :=
  Tree.checkToFrom_split_eq box17479_8_gram6_run box17479_8_gram6_left_eq box17479_8_gram6_right_eq box17479_8_gram7_checked box17479_8_gram8_checked

def box17479_8_gram4 : Tree 12 := .split 0 0x0 0 5 (71010625505894) box17479_8_gram5 box17479_8_gram6
private theorem box17479_8_gram4_checked : box17479_8_gram4.checkToFrom row17479Orientation.signs (fun _ => false) box17479_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box17479_8_gram4_run box17479_8_gram4_left_eq box17479_8_gram4_right_eq box17479_8_gram5_checked box17479_8_gram6_checked

def box17479_8_gram2 : Tree 12 := .split 0 0x0 1 5 (71693881273668) box17479_8_gram3 box17479_8_gram4
private theorem box17479_8_gram2_checked : box17479_8_gram2.checkToFrom row17479Orientation.signs (fun _ => false) box17479_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box17479_8_gram2_run box17479_8_gram2_left_eq box17479_8_gram2_right_eq box17479_8_gram3_checked box17479_8_gram4_checked

private def box17479_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_8_gram1_right.bind (run row17479Orientation.signs 5 0x40314310403143104051))).map Grid.toRows)
private def box17479_8_gram11_run0 : Option (Grid 12) := box17479_8_gram11_run0Rows.map Grid.ofRows
private theorem box17479_8_gram11_run0_eq : (box17479_8_gram1_right.bind (run row17479Orientation.signs 5 0x40314310403143104051)) = box17479_8_gram11_run0 := by decide +kernel

private theorem box17479_8_gram11_run : box17479_8_gram1_right.bind (run row17479Orientation.signs 5 0x40314310403143104051) = box17479_8_gram11_run0 :=
  box17479_8_gram11_run0_eq

private def box17479_8_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_8_gram11_run0 0 0 1 5 (71693881273668) false).map Grid.toRows)
private def box17479_8_gram11_left : Option (Grid 12) := box17479_8_gram11_leftRows.map Grid.ofRows
private theorem box17479_8_gram11_left_eq : splitChild? row17479Orientation.signs box17479_8_gram11_run0 0 0 1 5 (71693881273668) false = box17479_8_gram11_left := by decide +kernel

private def box17479_8_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_8_gram11_run0 0 0 1 5 (71693881273668) true).map Grid.toRows)
private def box17479_8_gram11_right : Option (Grid 12) := box17479_8_gram11_rightRows.map Grid.ofRows
private theorem box17479_8_gram11_right_eq : splitChild? row17479Orientation.signs box17479_8_gram11_run0 0 0 1 5 (71693881273668) true = box17479_8_gram11_right := by decide +kernel

private def box17479_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_8_gram11_left.bind (run row17479Orientation.signs 9 0x946064509430431060524051504140314310))).map Grid.toRows)
private def box17479_8_gram12_run0 : Option (Grid 12) := box17479_8_gram12_run0Rows.map Grid.ofRows
private theorem box17479_8_gram12_run0_eq : (box17479_8_gram11_left.bind (run row17479Orientation.signs 9 0x946064509430431060524051504140314310)) = box17479_8_gram12_run0 := by decide +kernel

private theorem box17479_8_gram12_run : box17479_8_gram11_left.bind (run row17479Orientation.signs 9 0x946064509430431060524051504140314310) = box17479_8_gram12_run0 :=
  box17479_8_gram12_run0_eq

def box17479_8_gram12 : Tree 12 := .close 9 0x946064509430431060524051504140314310
private theorem box17479_8_gram12_checked : box17479_8_gram12.checkToFrom row17479Orientation.signs (fun _ => false) box17479_8_gram11_left = true :=
  Tree.checkToFrom_close_eq box17479_8_gram12_run (by decide +kernel)

private def box17479_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_8_gram11_right.bind (run row17479Orientation.signs 11 0x50414031946043106052504140314310403143104051))).map Grid.toRows)
private def box17479_8_gram13_run0 : Option (Grid 12) := box17479_8_gram13_run0Rows.map Grid.ofRows
private theorem box17479_8_gram13_run0_eq : (box17479_8_gram11_right.bind (run row17479Orientation.signs 11 0x50414031946043106052504140314310403143104051)) = box17479_8_gram13_run0 := by decide +kernel

private theorem box17479_8_gram13_run : box17479_8_gram11_right.bind (run row17479Orientation.signs 11 0x50414031946043106052504140314310403143104051) = box17479_8_gram13_run0 :=
  box17479_8_gram13_run0_eq

private def box17479_8_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_8_gram13_run0 0 0 0 5 (148298786350373) false).map Grid.toRows)
private def box17479_8_gram13_left : Option (Grid 12) := box17479_8_gram13_leftRows.map Grid.ofRows
private theorem box17479_8_gram13_left_eq : splitChild? row17479Orientation.signs box17479_8_gram13_run0 0 0 0 5 (148298786350373) false = box17479_8_gram13_left := by decide +kernel

private def box17479_8_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_8_gram13_run0 0 0 0 5 (148298786350373) true).map Grid.toRows)
private def box17479_8_gram13_right : Option (Grid 12) := box17479_8_gram13_rightRows.map Grid.ofRows
private theorem box17479_8_gram13_right_eq : splitChild? row17479Orientation.signs box17479_8_gram13_run0 0 0 0 5 (148298786350373) true = box17479_8_gram13_right := by decide +kernel

private def box17479_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_8_gram13_left.bind (run row17479Orientation.signs 7 0x9265956090529265956060529540))).map Grid.toRows)
private def box17479_8_gram14_run0 : Option (Grid 12) := box17479_8_gram14_run0Rows.map Grid.ofRows
private theorem box17479_8_gram14_run0_eq : (box17479_8_gram13_left.bind (run row17479Orientation.signs 7 0x9265956090529265956060529540)) = box17479_8_gram14_run0 := by decide +kernel

private theorem box17479_8_gram14_run : box17479_8_gram13_left.bind (run row17479Orientation.signs 7 0x9265956090529265956060529540) = box17479_8_gram14_run0 :=
  box17479_8_gram14_run0_eq

private def box17479_8_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_8_gram14_run0 0 0 1 5 (94263702111541) false).map Grid.toRows)
private def box17479_8_gram14_left : Option (Grid 12) := box17479_8_gram14_leftRows.map Grid.ofRows
private theorem box17479_8_gram14_left_eq : splitChild? row17479Orientation.signs box17479_8_gram14_run0 0 0 1 5 (94263702111541) false = box17479_8_gram14_left := by decide +kernel

private def box17479_8_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_8_gram14_run0 0 0 1 5 (94263702111541) true).map Grid.toRows)
private def box17479_8_gram14_right : Option (Grid 12) := box17479_8_gram14_rightRows.map Grid.ofRows
private theorem box17479_8_gram14_right_eq : splitChild? row17479Orientation.signs box17479_8_gram14_run0 0 0 1 5 (94263702111541) true = box17479_8_gram14_right := by decide +kernel

private def box17479_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_8_gram14_left.bind (run row17479Orientation.signs 5 0x90659052953191505310))).map Grid.toRows)
private def box17479_8_gram15_run0 : Option (Grid 12) := box17479_8_gram15_run0Rows.map Grid.ofRows
private theorem box17479_8_gram15_run0_eq : (box17479_8_gram14_left.bind (run row17479Orientation.signs 5 0x90659052953191505310)) = box17479_8_gram15_run0 := by decide +kernel

private theorem box17479_8_gram15_run : box17479_8_gram14_left.bind (run row17479Orientation.signs 5 0x90659052953191505310) = box17479_8_gram15_run0 :=
  box17479_8_gram15_run0_eq

def box17479_8_gram15 : Tree 12 := .close 5 0x90659052953191505310
private theorem box17479_8_gram15_checked : box17479_8_gram15.checkToFrom row17479Orientation.signs (fun _ => false) box17479_8_gram14_left = true :=
  Tree.checkToFrom_close_eq box17479_8_gram15_run (by decide +kernel)

private def box17479_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_8_gram14_right.bind (run row17479Orientation.signs 13 0x9052926595609052926595609052926595609052926595609052))).map Grid.toRows)
private def box17479_8_gram16_run0 : Option (Grid 12) := box17479_8_gram16_run0Rows.map Grid.ofRows
private theorem box17479_8_gram16_run0_eq : (box17479_8_gram14_right.bind (run row17479Orientation.signs 13 0x9052926595609052926595609052926595609052926595609052)) = box17479_8_gram16_run0 := by decide +kernel

private theorem box17479_8_gram16_run : box17479_8_gram14_right.bind (run row17479Orientation.signs 13 0x9052926595609052926595609052926595609052926595609052) = box17479_8_gram16_run0 :=
  box17479_8_gram16_run0_eq

private def box17479_8_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_8_gram16_run0 0 0 0 5 (131882898882119) false).map Grid.toRows)
private def box17479_8_gram16_left : Option (Grid 12) := box17479_8_gram16_leftRows.map Grid.ofRows
private theorem box17479_8_gram16_left_eq : splitChild? row17479Orientation.signs box17479_8_gram16_run0 0 0 0 5 (131882898882119) false = box17479_8_gram16_left := by decide +kernel

private def box17479_8_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_8_gram16_run0 0 0 0 5 (131882898882119) true).map Grid.toRows)
private def box17479_8_gram16_right : Option (Grid 12) := box17479_8_gram16_rightRows.map Grid.ofRows
private theorem box17479_8_gram16_right_eq : splitChild? row17479Orientation.signs box17479_8_gram16_run0 0 0 0 5 (131882898882119) true = box17479_8_gram16_right := by decide +kernel

private def box17479_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_8_gram16_left.bind (run row17479Orientation.signs 12 0x209592659065953153909560519390536052956091505310))).map Grid.toRows)
private def box17479_8_gram17_run0 : Option (Grid 12) := box17479_8_gram17_run0Rows.map Grid.ofRows
private theorem box17479_8_gram17_run0_eq : (box17479_8_gram16_left.bind (run row17479Orientation.signs 12 0x209592659065953153909560519390536052956091505310)) = box17479_8_gram17_run0 := by decide +kernel

private theorem box17479_8_gram17_run : box17479_8_gram16_left.bind (run row17479Orientation.signs 12 0x209592659065953153909560519390536052956091505310) = box17479_8_gram17_run0 :=
  box17479_8_gram17_run0_eq

def box17479_8_gram17 : Tree 12 := .close 12 0x209592659065953153909560519390536052956091505310
private theorem box17479_8_gram17_checked : box17479_8_gram17.checkToFrom row17479Orientation.signs (fun _ => false) box17479_8_gram16_left = true :=
  Tree.checkToFrom_close_eq box17479_8_gram17_run (by decide +kernel)

private def box17479_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_8_gram16_right.bind (run row17479Orientation.signs 6 0x906590526052953191505310))).map Grid.toRows)
private def box17479_8_gram18_run0 : Option (Grid 12) := box17479_8_gram18_run0Rows.map Grid.ofRows
private theorem box17479_8_gram18_run0_eq : (box17479_8_gram16_right.bind (run row17479Orientation.signs 6 0x906590526052953191505310)) = box17479_8_gram18_run0 := by decide +kernel

private theorem box17479_8_gram18_run : box17479_8_gram16_right.bind (run row17479Orientation.signs 6 0x906590526052953191505310) = box17479_8_gram18_run0 :=
  box17479_8_gram18_run0_eq

def box17479_8_gram18 : Tree 12 := .close 6 0x906590526052953191505310
private theorem box17479_8_gram18_checked : box17479_8_gram18.checkToFrom row17479Orientation.signs (fun _ => false) box17479_8_gram16_right = true :=
  Tree.checkToFrom_close_eq box17479_8_gram18_run (by decide +kernel)

def box17479_8_gram16 : Tree 12 := .split 13 0x9052926595609052926595609052926595609052926595609052 0 5 (131882898882119) box17479_8_gram17 box17479_8_gram18
private theorem box17479_8_gram16_checked : box17479_8_gram16.checkToFrom row17479Orientation.signs (fun _ => false) box17479_8_gram14_right = true :=
  Tree.checkToFrom_split_eq box17479_8_gram16_run box17479_8_gram16_left_eq box17479_8_gram16_right_eq box17479_8_gram17_checked box17479_8_gram18_checked

def box17479_8_gram14 : Tree 12 := .split 7 0x9265956090529265956060529540 1 5 (94263702111541) box17479_8_gram15 box17479_8_gram16
private theorem box17479_8_gram14_checked : box17479_8_gram14.checkToFrom row17479Orientation.signs (fun _ => false) box17479_8_gram13_left = true :=
  Tree.checkToFrom_split_eq box17479_8_gram14_run box17479_8_gram14_left_eq box17479_8_gram14_right_eq box17479_8_gram15_checked box17479_8_gram16_checked

private def box17479_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_8_gram13_right.bind (run row17479Orientation.signs 32 0x90529241504140319560946091604250615021509530943043109265619391439562615260525041403121506340924095309430431092654051504140314250954095304310))).map Grid.toRows)
private def box17479_8_gram19_run0 : Option (Grid 12) := box17479_8_gram19_run0Rows.map Grid.ofRows
private theorem box17479_8_gram19_run0_eq : (box17479_8_gram13_right.bind (run row17479Orientation.signs 32 0x90529241504140319560946091604250615021509530943043109265619391439562615260525041403121506340924095309430431092654051504140314250954095304310)) = box17479_8_gram19_run0 := by decide +kernel

private def box17479_8_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_8_gram19_run0.bind (run row17479Orientation.signs 3 0x905292415041))).map Grid.toRows)
private def box17479_8_gram19_run32 : Option (Grid 12) := box17479_8_gram19_run32Rows.map Grid.ofRows
private theorem box17479_8_gram19_run32_eq : (box17479_8_gram19_run0.bind (run row17479Orientation.signs 3 0x905292415041)) = box17479_8_gram19_run32 := by decide +kernel

private theorem box17479_8_gram19_run : box17479_8_gram13_right.bind (run row17479Orientation.signs 35 0x90529241504140319560946091604250615021509530943043109265619391439562615260525041403121506340924095309430431092654051504140314250954095304310) = box17479_8_gram19_run32 :=
  run_from_eq row17479Orientation.signs 32 3 0x90529241504140319560946091604250615021509530943043109265619391439562615260525041403121506340924095309430431092654051504140314250954095304310 box17479_8_gram19_run0_eq (box17479_8_gram19_run32_eq)

def box17479_8_gram19 : Tree 12 := .close 35 0x90529241504140319560946091604250615021509530943043109265619391439562615260525041403121506340924095309430431092654051504140314250954095304310
private theorem box17479_8_gram19_checked : box17479_8_gram19.checkToFrom row17479Orientation.signs (fun _ => false) box17479_8_gram13_right = true :=
  Tree.checkToFrom_close_eq box17479_8_gram19_run (by decide +kernel)

def box17479_8_gram13 : Tree 12 := .split 11 0x50414031946043106052504140314310403143104051 0 5 (148298786350373) box17479_8_gram14 box17479_8_gram19
private theorem box17479_8_gram13_checked : box17479_8_gram13.checkToFrom row17479Orientation.signs (fun _ => false) box17479_8_gram11_right = true :=
  Tree.checkToFrom_split_eq box17479_8_gram13_run box17479_8_gram13_left_eq box17479_8_gram13_right_eq box17479_8_gram14_checked box17479_8_gram19_checked

def box17479_8_gram11 : Tree 12 := .split 5 0x40314310403143104051 1 5 (71693881273668) box17479_8_gram12 box17479_8_gram13
private theorem box17479_8_gram11_checked : box17479_8_gram11.checkToFrom row17479Orientation.signs (fun _ => false) box17479_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box17479_8_gram11_run box17479_8_gram11_left_eq box17479_8_gram11_right_eq box17479_8_gram12_checked box17479_8_gram13_checked

def box17479_8_gram1 : Tree 12 := .split 0 0x0 0 5 (115467011413866) box17479_8_gram2 box17479_8_gram11
private theorem box17479_8_gram1_checked : box17479_8_gram1.checkToFrom row17479Orientation.signs (fun _ => false) box17479_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box17479_8_gram1_run box17479_8_gram1_left_eq box17479_8_gram1_right_eq box17479_8_gram2_checked box17479_8_gram11_checked

private def box17479_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_8_gram0_right.bind (run row17479Orientation.signs 11 0x2130321021303210213032102130321021302185b581))).map Grid.toRows)
private def box17479_8_gram20_run0 : Option (Grid 12) := box17479_8_gram20_run0Rows.map Grid.ofRows
private theorem box17479_8_gram20_run0_eq : (box17479_8_gram0_right.bind (run row17479Orientation.signs 11 0x2130321021303210213032102130321021302185b581)) = box17479_8_gram20_run0 := by decide +kernel

private theorem box17479_8_gram20_run : box17479_8_gram0_right.bind (run row17479Orientation.signs 11 0x2130321021303210213032102130321021302185b581) = box17479_8_gram20_run0 :=
  box17479_8_gram20_run0_eq

private def box17479_8_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_8_gram20_run0 0 0 0 5 (120777480780724) false).map Grid.toRows)
private def box17479_8_gram20_left : Option (Grid 12) := box17479_8_gram20_leftRows.map Grid.ofRows
private theorem box17479_8_gram20_left_eq : splitChild? row17479Orientation.signs box17479_8_gram20_run0 0 0 0 5 (120777480780724) false = box17479_8_gram20_left := by decide +kernel

private def box17479_8_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_8_gram20_run0 0 0 0 5 (120777480780724) true).map Grid.toRows)
private def box17479_8_gram20_right : Option (Grid 12) := box17479_8_gram20_rightRows.map Grid.ofRows
private theorem box17479_8_gram20_right_eq : splitChild? row17479Orientation.signs box17479_8_gram20_run0 0 0 0 5 (120777480780724) true = box17479_8_gram20_right := by decide +kernel

private def box17479_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_8_gram20_left.bind (run row17479Orientation.signs 7 0x9460403143214320425140515120))).map Grid.toRows)
private def box17479_8_gram21_run0 : Option (Grid 12) := box17479_8_gram21_run0Rows.map Grid.ofRows
private theorem box17479_8_gram21_run0_eq : (box17479_8_gram20_left.bind (run row17479Orientation.signs 7 0x9460403143214320425140515120)) = box17479_8_gram21_run0 := by decide +kernel

private theorem box17479_8_gram21_run : box17479_8_gram20_left.bind (run row17479Orientation.signs 7 0x9460403143214320425140515120) = box17479_8_gram21_run0 :=
  box17479_8_gram21_run0_eq

private def box17479_8_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_8_gram21_run0 0 0 0 5 (79651552389207) false).map Grid.toRows)
private def box17479_8_gram21_left : Option (Grid 12) := box17479_8_gram21_leftRows.map Grid.ofRows
private theorem box17479_8_gram21_left_eq : splitChild? row17479Orientation.signs box17479_8_gram21_run0 0 0 0 5 (79651552389207) false = box17479_8_gram21_left := by decide +kernel

private def box17479_8_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_8_gram21_run0 0 0 0 5 (79651552389207) true).map Grid.toRows)
private def box17479_8_gram21_right : Option (Grid 12) := box17479_8_gram21_rightRows.map Grid.ofRows
private theorem box17479_8_gram21_right_eq : splitChild? row17479Orientation.signs box17479_8_gram21_run0 0 0 0 5 (79651552389207) true = box17479_8_gram21_right := by decide +kernel

private def box17479_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_8_gram21_left.bind (run row17479Orientation.signs 2 0x31202150))).map Grid.toRows)
private def box17479_8_gram22_run0 : Option (Grid 12) := box17479_8_gram22_run0Rows.map Grid.ofRows
private theorem box17479_8_gram22_run0_eq : (box17479_8_gram21_left.bind (run row17479Orientation.signs 2 0x31202150)) = box17479_8_gram22_run0 := by decide +kernel

private theorem box17479_8_gram22_run : box17479_8_gram21_left.bind (run row17479Orientation.signs 2 0x31202150) = box17479_8_gram22_run0 :=
  box17479_8_gram22_run0_eq

def box17479_8_gram22 : Tree 12 := .close 2 0x31202150
private theorem box17479_8_gram22_checked : box17479_8_gram22.checkToFrom row17479Orientation.signs (fun _ => false) box17479_8_gram21_left = true :=
  Tree.checkToFrom_close_eq box17479_8_gram22_run (by decide +kernel)

private def box17479_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_8_gram21_right.bind (run row17479Orientation.signs 23 0x21303210a39570959750a3502130321097a5a09592659560954021303210b054a25360524051a041432121505310))).map Grid.toRows)
private def box17479_8_gram23_run0 : Option (Grid 12) := box17479_8_gram23_run0Rows.map Grid.ofRows
private theorem box17479_8_gram23_run0_eq : (box17479_8_gram21_right.bind (run row17479Orientation.signs 23 0x21303210a39570959750a3502130321097a5a09592659560954021303210b054a25360524051a041432121505310)) = box17479_8_gram23_run0 := by decide +kernel

private theorem box17479_8_gram23_run : box17479_8_gram21_right.bind (run row17479Orientation.signs 23 0x21303210a39570959750a3502130321097a5a09592659560954021303210b054a25360524051a041432121505310) = box17479_8_gram23_run0 :=
  box17479_8_gram23_run0_eq

private def box17479_8_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_8_gram23_run0 0 0 1 5 (145804323541936) false).map Grid.toRows)
private def box17479_8_gram23_left : Option (Grid 12) := box17479_8_gram23_leftRows.map Grid.ofRows
private theorem box17479_8_gram23_left_eq : splitChild? row17479Orientation.signs box17479_8_gram23_run0 0 0 1 5 (145804323541936) false = box17479_8_gram23_left := by decide +kernel

private def box17479_8_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_8_gram23_run0 0 0 1 5 (145804323541936) true).map Grid.toRows)
private def box17479_8_gram23_right : Option (Grid 12) := box17479_8_gram23_rightRows.map Grid.ofRows
private theorem box17479_8_gram23_right_eq : splitChild? row17479Orientation.signs box17479_8_gram23_run0 0 0 1 5 (145804323541936) true = box17479_8_gram23_right := by decide +kernel

private def box17479_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_8_gram23_left.bind (run row17479Orientation.signs 6 0xb685a0728651a24361524251))).map Grid.toRows)
private def box17479_8_gram24_run0 : Option (Grid 12) := box17479_8_gram24_run0Rows.map Grid.ofRows
private theorem box17479_8_gram24_run0_eq : (box17479_8_gram23_left.bind (run row17479Orientation.signs 6 0xb685a0728651a24361524251)) = box17479_8_gram24_run0 := by decide +kernel

private theorem box17479_8_gram24_run : box17479_8_gram23_left.bind (run row17479Orientation.signs 6 0xb685a0728651a24361524251) = box17479_8_gram24_run0 :=
  box17479_8_gram24_run0_eq

private def box17479_8_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_8_gram24_run0 0 0 0 5 (100214516584965) false).map Grid.toRows)
private def box17479_8_gram24_left : Option (Grid 12) := box17479_8_gram24_leftRows.map Grid.ofRows
private theorem box17479_8_gram24_left_eq : splitChild? row17479Orientation.signs box17479_8_gram24_run0 0 0 0 5 (100214516584965) false = box17479_8_gram24_left := by decide +kernel

private def box17479_8_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_8_gram24_run0 0 0 0 5 (100214516584965) true).map Grid.toRows)
private def box17479_8_gram24_right : Option (Grid 12) := box17479_8_gram24_rightRows.map Grid.ofRows
private theorem box17479_8_gram24_right_eq : splitChild? row17479Orientation.signs box17479_8_gram24_run0 0 0 0 5 (100214516584965) true = box17479_8_gram24_right := by decide +kernel

private def box17479_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_8_gram24_left.bind (run row17479Orientation.signs 32 0x97a5a5b4b5a3ba43b543a543b3a27592b382a562ba32b2719231b3214321a69095609750a6502130532071203210a297b28797a5a3957095a075907592654253a2437592605242519231432195609750915021505310))).map Grid.toRows)
private def box17479_8_gram25_run0 : Option (Grid 12) := box17479_8_gram25_run0Rows.map Grid.ofRows
private theorem box17479_8_gram25_run0_eq : (box17479_8_gram24_left.bind (run row17479Orientation.signs 32 0x97a5a5b4b5a3ba43b543a543b3a27592b382a562ba32b2719231b3214321a69095609750a6502130532071203210a297b28797a5a3957095a075907592654253a2437592605242519231432195609750915021505310)) = box17479_8_gram25_run0 := by decide +kernel

private def box17479_8_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_8_gram25_run0.bind (run row17479Orientation.signs 11 0x97a5a5b4b5a3ba43b543a543b3a27592b382a562ba32))).map Grid.toRows)
private def box17479_8_gram25_run32 : Option (Grid 12) := box17479_8_gram25_run32Rows.map Grid.ofRows
private theorem box17479_8_gram25_run32_eq : (box17479_8_gram25_run0.bind (run row17479Orientation.signs 11 0x97a5a5b4b5a3ba43b543a543b3a27592b382a562ba32)) = box17479_8_gram25_run32 := by decide +kernel

private theorem box17479_8_gram25_run : box17479_8_gram24_left.bind (run row17479Orientation.signs 43 0x97a5a5b4b5a3ba43b543a543b3a27592b382a562ba32b2719231b3214321a69095609750a6502130532071203210a297b28797a5a3957095a075907592654253a2437592605242519231432195609750915021505310) = box17479_8_gram25_run32 :=
  run_from_eq row17479Orientation.signs 32 11 0x97a5a5b4b5a3ba43b543a543b3a27592b382a562ba32b2719231b3214321a69095609750a6502130532071203210a297b28797a5a3957095a075907592654253a2437592605242519231432195609750915021505310 box17479_8_gram25_run0_eq (box17479_8_gram25_run32_eq)

def box17479_8_gram25 : Tree 12 := .close 43 0x97a5a5b4b5a3ba43b543a543b3a27592b382a562ba32b2719231b3214321a69095609750a6502130532071203210a297b28797a5a3957095a075907592654253a2437592605242519231432195609750915021505310
private theorem box17479_8_gram25_checked : box17479_8_gram25.checkToFrom row17479Orientation.signs (fun _ => false) box17479_8_gram24_left = true :=
  Tree.checkToFrom_close_eq box17479_8_gram25_run (by decide +kernel)

private def box17479_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_8_gram24_right.bind (run row17479Orientation.signs 32 0x312032b8b29797a5b3a4b98398b27592b982b3824321b960986095609250b9a7b6a7b2a797a5b3a4b064a243769275929052b9429832b68142514321ba609750a650765092502130321097a5a395a0957095926580658132b681b671b0618651a69095609460765061502130712032107095a075425376926052b681b051405195609250615021505310))).map Grid.toRows)
private def box17479_8_gram26_run0 : Option (Grid 12) := box17479_8_gram26_run0Rows.map Grid.ofRows
private theorem box17479_8_gram26_run0_eq : (box17479_8_gram24_right.bind (run row17479Orientation.signs 32 0x312032b8b29797a5b3a4b98398b27592b982b3824321b960986095609250b9a7b6a7b2a797a5b3a4b064a243769275929052b9429832b68142514321ba609750a650765092502130321097a5a395a0957095926580658132b681b671b0618651a69095609460765061502130712032107095a075425376926052b681b051405195609250615021505310)) = box17479_8_gram26_run0 := by decide +kernel

private def box17479_8_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_8_gram26_run0.bind (run row17479Orientation.signs 32 0x312032b8b29797a5b3a4b98398b27592b982b3824321b960986095609250b9a7b6a7b2a797a5b3a4b064a243769275929052b9429832b68142514321ba609750a6507650925021303210))).map Grid.toRows)
private def box17479_8_gram26_run32 : Option (Grid 12) := box17479_8_gram26_run32Rows.map Grid.ofRows
private theorem box17479_8_gram26_run32_eq : (box17479_8_gram26_run0.bind (run row17479Orientation.signs 32 0x312032b8b29797a5b3a4b98398b27592b982b3824321b960986095609250b9a7b6a7b2a797a5b3a4b064a243769275929052b9429832b68142514321ba609750a6507650925021303210)) = box17479_8_gram26_run32 := by decide +kernel

private def box17479_8_gram26_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_8_gram26_run32.bind (run row17479Orientation.signs 5 0x312032b8b29797a5b3a4))).map Grid.toRows)
private def box17479_8_gram26_run64 : Option (Grid 12) := box17479_8_gram26_run64Rows.map Grid.ofRows
private theorem box17479_8_gram26_run64_eq : (box17479_8_gram26_run32.bind (run row17479Orientation.signs 5 0x312032b8b29797a5b3a4)) = box17479_8_gram26_run64 := by decide +kernel

private theorem box17479_8_gram26_run : box17479_8_gram24_right.bind (run row17479Orientation.signs 69 0x312032b8b29797a5b3a4b98398b27592b982b3824321b960986095609250b9a7b6a7b2a797a5b3a4b064a243769275929052b9429832b68142514321ba609750a650765092502130321097a5a395a0957095926580658132b681b671b0618651a69095609460765061502130712032107095a075425376926052b681b051405195609250615021505310) = box17479_8_gram26_run64 :=
  run_from_eq row17479Orientation.signs 32 37 0x312032b8b29797a5b3a4b98398b27592b982b3824321b960986095609250b9a7b6a7b2a797a5b3a4b064a243769275929052b9429832b68142514321ba609750a650765092502130321097a5a395a0957095926580658132b681b671b0618651a69095609460765061502130712032107095a075425376926052b681b051405195609250615021505310 box17479_8_gram26_run0_eq (run_from_eq row17479Orientation.signs 32 5 0x312032b8b29797a5b3a4b98398b27592b982b3824321b960986095609250b9a7b6a7b2a797a5b3a4b064a243769275929052b9429832b68142514321ba609750a6507650925021303210 box17479_8_gram26_run32_eq (box17479_8_gram26_run64_eq))

def box17479_8_gram26 : Tree 12 := .close 69 0x312032b8b29797a5b3a4b98398b27592b982b3824321b960986095609250b9a7b6a7b2a797a5b3a4b064a243769275929052b9429832b68142514321ba609750a650765092502130321097a5a395a0957095926580658132b681b671b0618651a69095609460765061502130712032107095a075425376926052b681b051405195609250615021505310
private theorem box17479_8_gram26_checked : box17479_8_gram26.checkToFrom row17479Orientation.signs (fun _ => false) box17479_8_gram24_right = true :=
  Tree.checkToFrom_close_eq box17479_8_gram26_run (by decide +kernel)

def box17479_8_gram24 : Tree 12 := .split 6 0xb685a0728651a24361524251 0 5 (100214516584965) box17479_8_gram25 box17479_8_gram26
private theorem box17479_8_gram24_checked : box17479_8_gram24.checkToFrom row17479Orientation.signs (fun _ => false) box17479_8_gram23_left = true :=
  Tree.checkToFrom_split_eq box17479_8_gram24_run box17479_8_gram24_left_eq box17479_8_gram24_right_eq box17479_8_gram25_checked box17479_8_gram26_checked

private def box17479_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_8_gram23_right.bind (run row17479Orientation.signs 2 0x31202185))).map Grid.toRows)
private def box17479_8_gram27_run0 : Option (Grid 12) := box17479_8_gram27_run0Rows.map Grid.ofRows
private theorem box17479_8_gram27_run0_eq : (box17479_8_gram23_right.bind (run row17479Orientation.signs 2 0x31202185)) = box17479_8_gram27_run0 := by decide +kernel

private theorem box17479_8_gram27_run : box17479_8_gram23_right.bind (run row17479Orientation.signs 2 0x31202185) = box17479_8_gram27_run0 :=
  box17479_8_gram27_run0_eq

def box17479_8_gram27 : Tree 12 := .close 2 0x31202185
private theorem box17479_8_gram27_checked : box17479_8_gram27.checkToFrom row17479Orientation.signs (fun _ => false) box17479_8_gram23_right = true :=
  Tree.checkToFrom_close_eq box17479_8_gram27_run (by decide +kernel)

def box17479_8_gram23 : Tree 12 := .split 23 0x21303210a39570959750a3502130321097a5a09592659560954021303210b054a25360524051a041432121505310 1 5 (145804323541936) box17479_8_gram24 box17479_8_gram27
private theorem box17479_8_gram23_checked : box17479_8_gram23.checkToFrom row17479Orientation.signs (fun _ => false) box17479_8_gram21_right = true :=
  Tree.checkToFrom_split_eq box17479_8_gram23_run box17479_8_gram23_left_eq box17479_8_gram23_right_eq box17479_8_gram24_checked box17479_8_gram27_checked

def box17479_8_gram21 : Tree 12 := .split 7 0x9460403143214320425140515120 0 5 (79651552389207) box17479_8_gram22 box17479_8_gram23
private theorem box17479_8_gram21_checked : box17479_8_gram21.checkToFrom row17479Orientation.signs (fun _ => false) box17479_8_gram20_left = true :=
  Tree.checkToFrom_split_eq box17479_8_gram21_run box17479_8_gram21_left_eq box17479_8_gram21_right_eq box17479_8_gram22_checked box17479_8_gram23_checked

private theorem box17479_8_gram28_run : box17479_8_gram20_right.bind (run row17479Orientation.signs 0 0x0) = box17479_8_gram20_right :=
  run_from_zero row17479Orientation.signs 0 box17479_8_gram20_right

private def box17479_8_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_8_gram20_right 0 0 0 5 (162578632005267) false).map Grid.toRows)
private def box17479_8_gram28_left : Option (Grid 12) := box17479_8_gram28_leftRows.map Grid.ofRows
private theorem box17479_8_gram28_left_eq : splitChild? row17479Orientation.signs box17479_8_gram20_right 0 0 0 5 (162578632005267) false = box17479_8_gram28_left := by decide +kernel

private def box17479_8_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_8_gram20_right 0 0 0 5 (162578632005267) true).map Grid.toRows)
private def box17479_8_gram28_right : Option (Grid 12) := box17479_8_gram28_rightRows.map Grid.ofRows
private theorem box17479_8_gram28_right_eq : splitChild? row17479Orientation.signs box17479_8_gram20_right 0 0 0 5 (162578632005267) true = box17479_8_gram28_right := by decide +kernel

private def box17479_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_8_gram28_left.bind (run row17479Orientation.signs 2 0x60525310))).map Grid.toRows)
private def box17479_8_gram29_run0 : Option (Grid 12) := box17479_8_gram29_run0Rows.map Grid.ofRows
private theorem box17479_8_gram29_run0_eq : (box17479_8_gram28_left.bind (run row17479Orientation.signs 2 0x60525310)) = box17479_8_gram29_run0 := by decide +kernel

private theorem box17479_8_gram29_run : box17479_8_gram28_left.bind (run row17479Orientation.signs 2 0x60525310) = box17479_8_gram29_run0 :=
  box17479_8_gram29_run0_eq

private def box17479_8_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_8_gram29_run0 0 0 1 5 (151223142054886) false).map Grid.toRows)
private def box17479_8_gram29_left : Option (Grid 12) := box17479_8_gram29_leftRows.map Grid.ofRows
private theorem box17479_8_gram29_left_eq : splitChild? row17479Orientation.signs box17479_8_gram29_run0 0 0 1 5 (151223142054886) false = box17479_8_gram29_left := by decide +kernel

private def box17479_8_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_8_gram29_run0 0 0 1 5 (151223142054886) true).map Grid.toRows)
private def box17479_8_gram29_right : Option (Grid 12) := box17479_8_gram29_rightRows.map Grid.ofRows
private theorem box17479_8_gram29_right_eq : splitChild? row17479Orientation.signs box17479_8_gram29_run0 0 0 1 5 (151223142054886) true = box17479_8_gram29_right := by decide +kernel

private def box17479_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_8_gram29_left.bind (run row17479Orientation.signs 8 0x95609543946040314321615242514051))).map Grid.toRows)
private def box17479_8_gram30_run0 : Option (Grid 12) := box17479_8_gram30_run0Rows.map Grid.ofRows
private theorem box17479_8_gram30_run0_eq : (box17479_8_gram29_left.bind (run row17479Orientation.signs 8 0x95609543946040314321615242514051)) = box17479_8_gram30_run0 := by decide +kernel

private theorem box17479_8_gram30_run : box17479_8_gram29_left.bind (run row17479Orientation.signs 8 0x95609543946040314321615242514051) = box17479_8_gram30_run0 :=
  box17479_8_gram30_run0_eq

private def box17479_8_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_8_gram30_run0 0 0 0 5 (141678056392995) false).map Grid.toRows)
private def box17479_8_gram30_left : Option (Grid 12) := box17479_8_gram30_leftRows.map Grid.ofRows
private theorem box17479_8_gram30_left_eq : splitChild? row17479Orientation.signs box17479_8_gram30_run0 0 0 0 5 (141678056392995) false = box17479_8_gram30_left := by decide +kernel

private def box17479_8_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_8_gram30_run0 0 0 0 5 (141678056392995) true).map Grid.toRows)
private def box17479_8_gram30_right : Option (Grid 12) := box17479_8_gram30_rightRows.map Grid.ofRows
private theorem box17479_8_gram30_right_eq : splitChild? row17479Orientation.signs box17479_8_gram30_run0 0 0 0 5 (141678056392995) true = box17479_8_gram30_right := by decide +kernel

private def box17479_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_8_gram30_left.bind (run row17479Orientation.signs 32 0xb67276b1b681b28186a0a6907690718061808130972080a9a8b780a7b297a08770a6a09697a5a86592658065a6b4b1546193ba83879276927592b982b382b97287b1b681768186a0a6906390956092507150983097207198a8b7b6a7b597b297a087a09697a5a895a39563957095ba85a68592658265b3a461938792769275929782905287b176b1b981b681b281a6908690956092507150983091308130a8b7b9a797a5a89563957095b985a075926582656193809387927592905287b1ba61a890a69086909860956097509250a150715071308610631097a56395a0957095b685a07592656193a14398529052b681956092508610631097a573a58795a39563957095b685926561939853905295606150631097a56395926580656193a0539053635260528651432195604250915021505310))).map Grid.toRows)
private def box17479_8_gram31_run0 : Option (Grid 12) := box17479_8_gram31_run0Rows.map Grid.ofRows
private theorem box17479_8_gram31_run0_eq : (box17479_8_gram30_left.bind (run row17479Orientation.signs 32 0xb67276b1b681b28186a0a6907690718061808130972080a9a8b780a7b297a08770a6a09697a5a86592658065a6b4b1546193ba83879276927592b982b382b97287b1b681768186a0a6906390956092507150983097207198a8b7b6a7b597b297a087a09697a5a895a39563957095ba85a68592658265b3a461938792769275929782905287b176b1b981b681b281a6908690956092507150983091308130a8b7b9a797a5a89563957095b985a075926582656193809387927592905287b1ba61a890a69086909860956097509250a150715071308610631097a56395a0957095b685a07592656193a14398529052b681956092508610631097a573a58795a39563957095b685926561939853905295606150631097a56395926580656193a0539053635260528651432195604250915021505310)) = box17479_8_gram31_run0 := by decide +kernel

private def box17479_8_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_8_gram31_run0.bind (run row17479Orientation.signs 32 0xb67276b1b681b28186a0a6907690718061808130972080a9a8b780a7b297a08770a6a09697a5a86592658065a6b4b1546193ba83879276927592b982b382b97287b1b681768186a0a6906390956092507150983097207198a8b7b6a7b597b297a087a09697a5a895a39563957095ba85a68592658265b3a461938792769275929782905287b176b1b981b681b281a6908690956092507150983091308130a8b7b9a797a5a89563957095b985a075926582656193809387927592905287b1ba61a890a69086909860956097509250a150715071308610631097a56395a0957095b685a07592656193a14398529052b68195609250))).map Grid.toRows)
private def box17479_8_gram31_run32 : Option (Grid 12) := box17479_8_gram31_run32Rows.map Grid.ofRows
private theorem box17479_8_gram31_run32_eq : (box17479_8_gram31_run0.bind (run row17479Orientation.signs 32 0xb67276b1b681b28186a0a6907690718061808130972080a9a8b780a7b297a08770a6a09697a5a86592658065a6b4b1546193ba83879276927592b982b382b97287b1b681768186a0a6906390956092507150983097207198a8b7b6a7b597b297a087a09697a5a895a39563957095ba85a68592658265b3a461938792769275929782905287b176b1b981b681b281a6908690956092507150983091308130a8b7b9a797a5a89563957095b985a075926582656193809387927592905287b1ba61a890a69086909860956097509250a150715071308610631097a56395a0957095b685a07592656193a14398529052b68195609250)) = box17479_8_gram31_run32 := by decide +kernel

private def box17479_8_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_8_gram31_run32.bind (run row17479Orientation.signs 32 0xb67276b1b681b28186a0a6907690718061808130972080a9a8b780a7b297a08770a6a09697a5a86592658065a6b4b1546193ba83879276927592b982b382b97287b1b681768186a0a6906390956092507150983097207198a8b7b6a7b597b297a087a09697a5a895a39563957095ba85a68592658265b3a461938792769275929782905287b176b1b981b681b281a6908690956092507150983091308130a8b7b9a797a5a89563957095b985a075926582656193))).map Grid.toRows)
private def box17479_8_gram31_run64 : Option (Grid 12) := box17479_8_gram31_run64Rows.map Grid.ofRows
private theorem box17479_8_gram31_run64_eq : (box17479_8_gram31_run32.bind (run row17479Orientation.signs 32 0xb67276b1b681b28186a0a6907690718061808130972080a9a8b780a7b297a08770a6a09697a5a86592658065a6b4b1546193ba83879276927592b982b382b97287b1b681768186a0a6906390956092507150983097207198a8b7b6a7b597b297a087a09697a5a895a39563957095ba85a68592658265b3a461938792769275929782905287b176b1b981b681b281a6908690956092507150983091308130a8b7b9a797a5a89563957095b985a075926582656193)) = box17479_8_gram31_run64 := by decide +kernel

private def box17479_8_gram31_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_8_gram31_run64.bind (run row17479Orientation.signs 32 0xb67276b1b681b28186a0a6907690718061808130972080a9a8b780a7b297a08770a6a09697a5a86592658065a6b4b1546193ba83879276927592b982b382b97287b1b681768186a0a6906390956092507150983097207198a8b7b6a7b597b297a087a09697a5a895a39563957095ba85a6859265))).map Grid.toRows)
private def box17479_8_gram31_run96 : Option (Grid 12) := box17479_8_gram31_run96Rows.map Grid.ofRows
private theorem box17479_8_gram31_run96_eq : (box17479_8_gram31_run64.bind (run row17479Orientation.signs 32 0xb67276b1b681b28186a0a6907690718061808130972080a9a8b780a7b297a08770a6a09697a5a86592658065a6b4b1546193ba83879276927592b982b382b97287b1b681768186a0a6906390956092507150983097207198a8b7b6a7b597b297a087a09697a5a895a39563957095ba85a6859265)) = box17479_8_gram31_run96 := by decide +kernel

private def box17479_8_gram31_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_8_gram31_run96.bind (run row17479Orientation.signs 26 0xb67276b1b681b28186a0a6907690718061808130972080a9a8b780a7b297a08770a6a09697a5a86592658065a6b4b1546193ba83))).map Grid.toRows)
private def box17479_8_gram31_run128 : Option (Grid 12) := box17479_8_gram31_run128Rows.map Grid.ofRows
private theorem box17479_8_gram31_run128_eq : (box17479_8_gram31_run96.bind (run row17479Orientation.signs 26 0xb67276b1b681b28186a0a6907690718061808130972080a9a8b780a7b297a08770a6a09697a5a86592658065a6b4b1546193ba83)) = box17479_8_gram31_run128 := by decide +kernel

private theorem box17479_8_gram31_run : box17479_8_gram30_left.bind (run row17479Orientation.signs 154 0xb67276b1b681b28186a0a6907690718061808130972080a9a8b780a7b297a08770a6a09697a5a86592658065a6b4b1546193ba83879276927592b982b382b97287b1b681768186a0a6906390956092507150983097207198a8b7b6a7b597b297a087a09697a5a895a39563957095ba85a68592658265b3a461938792769275929782905287b176b1b981b681b281a6908690956092507150983091308130a8b7b9a797a5a89563957095b985a075926582656193809387927592905287b1ba61a890a69086909860956097509250a150715071308610631097a56395a0957095b685a07592656193a14398529052b681956092508610631097a573a58795a39563957095b685926561939853905295606150631097a56395926580656193a0539053635260528651432195604250915021505310) = box17479_8_gram31_run128 :=
  run_from_eq row17479Orientation.signs 32 122 0xb67276b1b681b28186a0a6907690718061808130972080a9a8b780a7b297a08770a6a09697a5a86592658065a6b4b1546193ba83879276927592b982b382b97287b1b681768186a0a6906390956092507150983097207198a8b7b6a7b597b297a087a09697a5a895a39563957095ba85a68592658265b3a461938792769275929782905287b176b1b981b681b281a6908690956092507150983091308130a8b7b9a797a5a89563957095b985a075926582656193809387927592905287b1ba61a890a69086909860956097509250a150715071308610631097a56395a0957095b685a07592656193a14398529052b681956092508610631097a573a58795a39563957095b685926561939853905295606150631097a56395926580656193a0539053635260528651432195604250915021505310 box17479_8_gram31_run0_eq (run_from_eq row17479Orientation.signs 32 90 0xb67276b1b681b28186a0a6907690718061808130972080a9a8b780a7b297a08770a6a09697a5a86592658065a6b4b1546193ba83879276927592b982b382b97287b1b681768186a0a6906390956092507150983097207198a8b7b6a7b597b297a087a09697a5a895a39563957095ba85a68592658265b3a461938792769275929782905287b176b1b981b681b281a6908690956092507150983091308130a8b7b9a797a5a89563957095b985a075926582656193809387927592905287b1ba61a890a69086909860956097509250a150715071308610631097a56395a0957095b685a07592656193a14398529052b68195609250 box17479_8_gram31_run32_eq (run_from_eq row17479Orientation.signs 32 58 0xb67276b1b681b28186a0a6907690718061808130972080a9a8b780a7b297a08770a6a09697a5a86592658065a6b4b1546193ba83879276927592b982b382b97287b1b681768186a0a6906390956092507150983097207198a8b7b6a7b597b297a087a09697a5a895a39563957095ba85a68592658265b3a461938792769275929782905287b176b1b981b681b281a6908690956092507150983091308130a8b7b9a797a5a89563957095b985a075926582656193 box17479_8_gram31_run64_eq (run_from_eq row17479Orientation.signs 32 26 0xb67276b1b681b28186a0a6907690718061808130972080a9a8b780a7b297a08770a6a09697a5a86592658065a6b4b1546193ba83879276927592b982b382b97287b1b681768186a0a6906390956092507150983097207198a8b7b6a7b597b297a087a09697a5a895a39563957095ba85a6859265 box17479_8_gram31_run96_eq (box17479_8_gram31_run128_eq))))

def box17479_8_gram31 : Tree 12 := .close 154 0xb67276b1b681b28186a0a6907690718061808130972080a9a8b780a7b297a08770a6a09697a5a86592658065a6b4b1546193ba83879276927592b982b382b97287b1b681768186a0a6906390956092507150983097207198a8b7b6a7b597b297a087a09697a5a895a39563957095ba85a68592658265b3a461938792769275929782905287b176b1b981b681b281a6908690956092507150983091308130a8b7b9a797a5a89563957095b985a075926582656193809387927592905287b1ba61a890a69086909860956097509250a150715071308610631097a56395a0957095b685a07592656193a14398529052b681956092508610631097a573a58795a39563957095b685926561939853905295606150631097a56395926580656193a0539053635260528651432195604250915021505310
private theorem box17479_8_gram31_checked : box17479_8_gram31.checkToFrom row17479Orientation.signs (fun _ => false) box17479_8_gram30_left = true :=
  Tree.checkToFrom_close_eq box17479_8_gram31_run (by decide +kernel)

private def box17479_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_8_gram30_right.bind (run row17479Orientation.signs 3 0x529692509530))).map Grid.toRows)
private def box17479_8_gram32_run0 : Option (Grid 12) := box17479_8_gram32_run0Rows.map Grid.ofRows
private theorem box17479_8_gram32_run0_eq : (box17479_8_gram30_right.bind (run row17479Orientation.signs 3 0x529692509530)) = box17479_8_gram32_run0 := by decide +kernel

private theorem box17479_8_gram32_run : box17479_8_gram30_right.bind (run row17479Orientation.signs 3 0x529692509530) = box17479_8_gram32_run0 :=
  box17479_8_gram32_run0_eq

def box17479_8_gram32 : Tree 12 := .close 3 0x529692509530
private theorem box17479_8_gram32_checked : box17479_8_gram32.checkToFrom row17479Orientation.signs (fun _ => false) box17479_8_gram30_right = true :=
  Tree.checkToFrom_close_eq box17479_8_gram32_run (by decide +kernel)

def box17479_8_gram30 : Tree 12 := .split 8 0x95609543946040314321615242514051 0 5 (141678056392995) box17479_8_gram31 box17479_8_gram32
private theorem box17479_8_gram30_checked : box17479_8_gram30.checkToFrom row17479Orientation.signs (fun _ => false) box17479_8_gram29_left = true :=
  Tree.checkToFrom_split_eq box17479_8_gram30_run box17479_8_gram30_left_eq box17479_8_gram30_right_eq box17479_8_gram31_checked box17479_8_gram32_checked

private def box17479_8_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_8_gram29_right.bind (run row17479Orientation.signs 1 0x2185))).map Grid.toRows)
private def box17479_8_gram33_run0 : Option (Grid 12) := box17479_8_gram33_run0Rows.map Grid.ofRows
private theorem box17479_8_gram33_run0_eq : (box17479_8_gram29_right.bind (run row17479Orientation.signs 1 0x2185)) = box17479_8_gram33_run0 := by decide +kernel

private theorem box17479_8_gram33_run : box17479_8_gram29_right.bind (run row17479Orientation.signs 1 0x2185) = box17479_8_gram33_run0 :=
  box17479_8_gram33_run0_eq

def box17479_8_gram33 : Tree 12 := .close 1 0x2185
private theorem box17479_8_gram33_checked : box17479_8_gram33.checkToFrom row17479Orientation.signs (fun _ => false) box17479_8_gram29_right = true :=
  Tree.checkToFrom_close_eq box17479_8_gram33_run (by decide +kernel)

def box17479_8_gram29 : Tree 12 := .split 2 0x60525310 1 5 (151223142054886) box17479_8_gram30 box17479_8_gram33
private theorem box17479_8_gram29_checked : box17479_8_gram29.checkToFrom row17479Orientation.signs (fun _ => false) box17479_8_gram28_left = true :=
  Tree.checkToFrom_split_eq box17479_8_gram29_run box17479_8_gram29_left_eq box17479_8_gram29_right_eq box17479_8_gram30_checked box17479_8_gram33_checked

private def box17479_8_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_8_gram28_right.bind (run row17479Orientation.signs 2 0x10535120))).map Grid.toRows)
private def box17479_8_gram34_run0 : Option (Grid 12) := box17479_8_gram34_run0Rows.map Grid.ofRows
private theorem box17479_8_gram34_run0_eq : (box17479_8_gram28_right.bind (run row17479Orientation.signs 2 0x10535120)) = box17479_8_gram34_run0 := by decide +kernel

private theorem box17479_8_gram34_run : box17479_8_gram28_right.bind (run row17479Orientation.signs 2 0x10535120) = box17479_8_gram34_run0 :=
  box17479_8_gram34_run0_eq

def box17479_8_gram34 : Tree 12 := .close 2 0x10535120
private theorem box17479_8_gram34_checked : box17479_8_gram34.checkToFrom row17479Orientation.signs (fun _ => false) box17479_8_gram28_right = true :=
  Tree.checkToFrom_close_eq box17479_8_gram34_run (by decide +kernel)

def box17479_8_gram28 : Tree 12 := .split 0 0x0 0 5 (162578632005267) box17479_8_gram29 box17479_8_gram34
private theorem box17479_8_gram28_checked : box17479_8_gram28.checkToFrom row17479Orientation.signs (fun _ => false) box17479_8_gram20_right = true :=
  Tree.checkToFrom_split_eq box17479_8_gram28_run box17479_8_gram28_left_eq box17479_8_gram28_right_eq box17479_8_gram29_checked box17479_8_gram34_checked

def box17479_8_gram20 : Tree 12 := .split 11 0x2130321021303210213032102130321021302185b581 0 5 (120777480780724) box17479_8_gram21 box17479_8_gram28
private theorem box17479_8_gram20_checked : box17479_8_gram20.checkToFrom row17479Orientation.signs (fun _ => false) box17479_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box17479_8_gram20_run box17479_8_gram20_left_eq box17479_8_gram20_right_eq box17479_8_gram21_checked box17479_8_gram28_checked

def box17479_8_gram0 : Tree 12 := .split 4 0x4031a87542535082 1 5 (116833522949415) box17479_8_gram1 box17479_8_gram20
private theorem box17479_8_gram0_checked : box17479_8_gram0.checkToFrom row17479Orientation.signs (fun _ => false) box17479_8_start = true :=
  Tree.checkToFrom_split_eq box17479_8_gram0_run box17479_8_gram0_left_eq box17479_8_gram0_right_eq box17479_8_gram1_checked box17479_8_gram20_checked

def box17479_8 : CoherenceTree 12 := .box box17479_8_gram0

theorem box17479_8_checked : box17479_8.withAngles row17479Pattern row17479Orientation.signs row17479Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17479Pattern) (s := row17479Orientation.signs) (cuts := row17479Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box17479_8_gram0)
    box17479_8_start_eq box17479_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
