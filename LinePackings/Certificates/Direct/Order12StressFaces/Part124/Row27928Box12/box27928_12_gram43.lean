module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box12.Bounds

/-! # Gram checks for row 27928 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27928_12_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_12_gram1_right.bind (run row27928Orientation.signs 1 0xb165))).map Grid.toRows)
private def box27928_12_gram43_run0 : Option (Grid 12) := box27928_12_gram43_run0Rows.map Grid.ofRows
private theorem box27928_12_gram43_run0_eq : (box27928_12_gram1_right.bind (run row27928Orientation.signs 1 0xb165)) = box27928_12_gram43_run0 := by decide +kernel

private theorem box27928_12_gram43_run : box27928_12_gram1_right.bind (run row27928Orientation.signs 1 0xb165) = box27928_12_gram43_run0 :=
  box27928_12_gram43_run0_eq

private def box27928_12_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_12_gram43_run0 0 0 1 9 (65538570751123) false).map Grid.toRows)
private def box27928_12_gram43_left : Option (Grid 12) := box27928_12_gram43_leftRows.map Grid.ofRows
private theorem box27928_12_gram43_left_eq : splitChild? row27928Orientation.signs box27928_12_gram43_run0 0 0 1 9 (65538570751123) false = box27928_12_gram43_left := by decide +kernel

private def box27928_12_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_12_gram43_run0 0 0 1 9 (65538570751123) true).map Grid.toRows)
private def box27928_12_gram43_right : Option (Grid 12) := box27928_12_gram43_rightRows.map Grid.ofRows
private theorem box27928_12_gram43_right_eq : splitChild? row27928Orientation.signs box27928_12_gram43_run0 0 0 1 9 (65538570751123) true = box27928_12_gram43_right := by decide +kernel

private def box27928_12_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_12_gram43_left.bind (run row27928Orientation.signs 2 0x82912190))).map Grid.toRows)
private def box27928_12_gram44_run0 : Option (Grid 12) := box27928_12_gram44_run0Rows.map Grid.ofRows
private theorem box27928_12_gram44_run0_eq : (box27928_12_gram43_left.bind (run row27928Orientation.signs 2 0x82912190)) = box27928_12_gram44_run0 := by decide +kernel

private theorem box27928_12_gram44_run : box27928_12_gram43_left.bind (run row27928Orientation.signs 2 0x82912190) = box27928_12_gram44_run0 :=
  box27928_12_gram44_run0_eq

private def box27928_12_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_12_gram44_run0 0 0 1 6 (126937626964281) false).map Grid.toRows)
private def box27928_12_gram44_left : Option (Grid 12) := box27928_12_gram44_leftRows.map Grid.ofRows
private theorem box27928_12_gram44_left_eq : splitChild? row27928Orientation.signs box27928_12_gram44_run0 0 0 1 6 (126937626964281) false = box27928_12_gram44_left := by decide +kernel

private def box27928_12_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_12_gram44_run0 0 0 1 6 (126937626964281) true).map Grid.toRows)
private def box27928_12_gram44_right : Option (Grid 12) := box27928_12_gram44_rightRows.map Grid.ofRows
private theorem box27928_12_gram44_right_eq : splitChild? row27928Orientation.signs box27928_12_gram44_run0 0 0 1 6 (126937626964281) true = box27928_12_gram44_right := by decide +kernel

private def box27928_12_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_12_gram44_left.bind (run row27928Orientation.signs 3 0xa19652616031))).map Grid.toRows)
private def box27928_12_gram45_run0 : Option (Grid 12) := box27928_12_gram45_run0Rows.map Grid.ofRows
private theorem box27928_12_gram45_run0_eq : (box27928_12_gram44_left.bind (run row27928Orientation.signs 3 0xa19652616031)) = box27928_12_gram45_run0 := by decide +kernel

private theorem box27928_12_gram45_run : box27928_12_gram44_left.bind (run row27928Orientation.signs 3 0xa19652616031) = box27928_12_gram45_run0 :=
  box27928_12_gram45_run0_eq

private def box27928_12_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_12_gram45_run0 0 0 1 9 (48095594128445) false).map Grid.toRows)
private def box27928_12_gram45_left : Option (Grid 12) := box27928_12_gram45_leftRows.map Grid.ofRows
private theorem box27928_12_gram45_left_eq : splitChild? row27928Orientation.signs box27928_12_gram45_run0 0 0 1 9 (48095594128445) false = box27928_12_gram45_left := by decide +kernel

private def box27928_12_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_12_gram45_run0 0 0 1 9 (48095594128445) true).map Grid.toRows)
private def box27928_12_gram45_right : Option (Grid 12) := box27928_12_gram45_rightRows.map Grid.ofRows
private theorem box27928_12_gram45_right_eq : splitChild? row27928Orientation.signs box27928_12_gram45_run0 0 0 1 9 (48095594128445) true = box27928_12_gram45_right := by decide +kernel

private def box27928_12_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_12_gram45_left.bind (run row27928Orientation.signs 6 0x841080918193862195212190))).map Grid.toRows)
private def box27928_12_gram46_run0 : Option (Grid 12) := box27928_12_gram46_run0Rows.map Grid.ofRows
private theorem box27928_12_gram46_run0_eq : (box27928_12_gram45_left.bind (run row27928Orientation.signs 6 0x841080918193862195212190)) = box27928_12_gram46_run0 := by decide +kernel

private theorem box27928_12_gram46_run : box27928_12_gram45_left.bind (run row27928Orientation.signs 6 0x841080918193862195212190) = box27928_12_gram46_run0 :=
  box27928_12_gram46_run0_eq

private def box27928_12_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_12_gram46_run0 0 0 1 6 (111447167230518) false).map Grid.toRows)
private def box27928_12_gram46_left : Option (Grid 12) := box27928_12_gram46_leftRows.map Grid.ofRows
private theorem box27928_12_gram46_left_eq : splitChild? row27928Orientation.signs box27928_12_gram46_run0 0 0 1 6 (111447167230518) false = box27928_12_gram46_left := by decide +kernel

private def box27928_12_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_12_gram46_run0 0 0 1 6 (111447167230518) true).map Grid.toRows)
private def box27928_12_gram46_right : Option (Grid 12) := box27928_12_gram46_rightRows.map Grid.ofRows
private theorem box27928_12_gram46_right_eq : splitChild? row27928Orientation.signs box27928_12_gram46_run0 0 0 1 6 (111447167230518) true = box27928_12_gram46_right := by decide +kernel

private def box27928_12_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_12_gram46_left.bind (run row27928Orientation.signs 15 0xb398b983b398b983b398b983b398b983b398b98394a1b398a196b9539561))).map Grid.toRows)
private def box27928_12_gram47_run0 : Option (Grid 12) := box27928_12_gram47_run0Rows.map Grid.ofRows
private theorem box27928_12_gram47_run0_eq : (box27928_12_gram46_left.bind (run row27928Orientation.signs 15 0xb398b983b398b983b398b983b398b983b398b98394a1b398a196b9539561)) = box27928_12_gram47_run0 := by decide +kernel

private theorem box27928_12_gram47_run : box27928_12_gram46_left.bind (run row27928Orientation.signs 15 0xb398b983b398b983b398b983b398b983b398b98394a1b398a196b9539561) = box27928_12_gram47_run0 :=
  box27928_12_gram47_run0_eq

private def box27928_12_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_12_gram47_run0 0 0 1 9 (39374105817106) false).map Grid.toRows)
private def box27928_12_gram47_left : Option (Grid 12) := box27928_12_gram47_leftRows.map Grid.ofRows
private theorem box27928_12_gram47_left_eq : splitChild? row27928Orientation.signs box27928_12_gram47_run0 0 0 1 9 (39374105817106) false = box27928_12_gram47_left := by decide +kernel

private def box27928_12_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_12_gram47_run0 0 0 1 9 (39374105817106) true).map Grid.toRows)
private def box27928_12_gram47_right : Option (Grid 12) := box27928_12_gram47_rightRows.map Grid.ofRows
private theorem box27928_12_gram47_right_eq : splitChild? row27928Orientation.signs box27928_12_gram47_run0 0 0 1 9 (39374105817106) true = box27928_12_gram47_right := by decide +kernel

private def box27928_12_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_12_gram47_left.bind (run row27928Orientation.signs 24 0x642121909240642042b7b4916491b291429140912190b198b186b695b98394a18691b398a1968193b953609195619031))).map Grid.toRows)
private def box27928_12_gram48_run0 : Option (Grid 12) := box27928_12_gram48_run0Rows.map Grid.ofRows
private theorem box27928_12_gram48_run0_eq : (box27928_12_gram47_left.bind (run row27928Orientation.signs 24 0x642121909240642042b7b4916491b291429140912190b198b186b695b98394a18691b398a1968193b953609195619031)) = box27928_12_gram48_run0 := by decide +kernel

private theorem box27928_12_gram48_run : box27928_12_gram47_left.bind (run row27928Orientation.signs 24 0x642121909240642042b7b4916491b291429140912190b198b186b695b98394a18691b398a1968193b953609195619031) = box27928_12_gram48_run0 :=
  box27928_12_gram48_run0_eq

def box27928_12_gram48 : Tree 12 := .close 24 0x642121909240642042b7b4916491b291429140912190b198b186b695b98394a18691b398a1968193b953609195619031
private theorem box27928_12_gram48_checked : box27928_12_gram48.checkToFrom row27928Orientation.signs (fun _ => false) box27928_12_gram47_left = true :=
  Tree.checkToFrom_close_eq box27928_12_gram48_run (by decide +kernel)

private def box27928_12_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_12_gram47_right.bind (run row27928Orientation.signs 32 0x43212130321032b842b72194b274b283b472b4914391429194a042b7b386b186b274b983b283b653a062b4914291409194a0a296b386b186b695b9836083a0628691a2918291a0918091409153619261326194a02190b398a19621968193b9836083b953a06286916391a2918091609140919561926190312190))).map Grid.toRows)
private def box27928_12_gram49_run0 : Option (Grid 12) := box27928_12_gram49_run0Rows.map Grid.ofRows
private theorem box27928_12_gram49_run0_eq : (box27928_12_gram47_right.bind (run row27928Orientation.signs 32 0x43212130321032b842b72194b274b283b472b4914391429194a042b7b386b186b274b983b283b653a062b4914291409194a0a296b386b186b695b9836083a0628691a2918291a0918091409153619261326194a02190b398a19621968193b9836083b953a06286916391a2918091609140919561926190312190)) = box27928_12_gram49_run0 := by decide +kernel

private def box27928_12_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_12_gram49_run0.bind (run row27928Orientation.signs 29 0x43212130321032b842b72194b274b283b472b4914391429194a042b7b386b186b274b983b283b653a062b4914291409194a0a296b386b186b695))).map Grid.toRows)
private def box27928_12_gram49_run32 : Option (Grid 12) := box27928_12_gram49_run32Rows.map Grid.ofRows
private theorem box27928_12_gram49_run32_eq : (box27928_12_gram49_run0.bind (run row27928Orientation.signs 29 0x43212130321032b842b72194b274b283b472b4914391429194a042b7b386b186b274b983b283b653a062b4914291409194a0a296b386b186b695)) = box27928_12_gram49_run32 := by decide +kernel

private theorem box27928_12_gram49_run : box27928_12_gram47_right.bind (run row27928Orientation.signs 61 0x43212130321032b842b72194b274b283b472b4914391429194a042b7b386b186b274b983b283b653a062b4914291409194a0a296b386b186b695b9836083a0628691a2918291a0918091409153619261326194a02190b398a19621968193b9836083b953a06286916391a2918091609140919561926190312190) = box27928_12_gram49_run32 :=
  run_from_eq row27928Orientation.signs 32 29 0x43212130321032b842b72194b274b283b472b4914391429194a042b7b386b186b274b983b283b653a062b4914291409194a0a296b386b186b695b9836083a0628691a2918291a0918091409153619261326194a02190b398a19621968193b9836083b953a06286916391a2918091609140919561926190312190 box27928_12_gram49_run0_eq (box27928_12_gram49_run32_eq)

def box27928_12_gram49 : Tree 12 := .close 61 0x43212130321032b842b72194b274b283b472b4914391429194a042b7b386b186b274b983b283b653a062b4914291409194a0a296b386b186b695b9836083a0628691a2918291a0918091409153619261326194a02190b398a19621968193b9836083b953a06286916391a2918091609140919561926190312190
private theorem box27928_12_gram49_checked : box27928_12_gram49.checkToFrom row27928Orientation.signs (fun _ => false) box27928_12_gram47_right = true :=
  Tree.checkToFrom_close_eq box27928_12_gram49_run (by decide +kernel)

def box27928_12_gram47 : Tree 12 := .split 15 0xb398b983b398b983b398b983b398b983b398b98394a1b398a196b9539561 1 9 (39374105817106) box27928_12_gram48 box27928_12_gram49
private theorem box27928_12_gram47_checked : box27928_12_gram47.checkToFrom row27928Orientation.signs (fun _ => false) box27928_12_gram46_left = true :=
  Tree.checkToFrom_split_eq box27928_12_gram47_run box27928_12_gram47_left_eq box27928_12_gram47_right_eq box27928_12_gram48_checked box27928_12_gram49_checked

private def box27928_12_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_12_gram46_right.bind (run row27928Orientation.signs 18 0xb398b983b9539521b398b983b95352619521b398a2962196b953a2919561946192615261))).map Grid.toRows)
private def box27928_12_gram50_run0 : Option (Grid 12) := box27928_12_gram50_run0Rows.map Grid.ofRows
private theorem box27928_12_gram50_run0_eq : (box27928_12_gram46_right.bind (run row27928Orientation.signs 18 0xb398b983b9539521b398b983b95352619521b398a2962196b953a2919561946192615261)) = box27928_12_gram50_run0 := by decide +kernel

private theorem box27928_12_gram50_run : box27928_12_gram46_right.bind (run row27928Orientation.signs 18 0xb398b983b9539521b398b983b95352619521b398a2962196b953a2919561946192615261) = box27928_12_gram50_run0 :=
  box27928_12_gram50_run0_eq

private def box27928_12_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_12_gram50_run0 0 0 1 9 (39374105817106) false).map Grid.toRows)
private def box27928_12_gram50_left : Option (Grid 12) := box27928_12_gram50_leftRows.map Grid.ofRows
private theorem box27928_12_gram50_left_eq : splitChild? row27928Orientation.signs box27928_12_gram50_run0 0 0 1 9 (39374105817106) false = box27928_12_gram50_left := by decide +kernel

private def box27928_12_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_12_gram50_run0 0 0 1 9 (39374105817106) true).map Grid.toRows)
private def box27928_12_gram50_right : Option (Grid 12) := box27928_12_gram50_rightRows.map Grid.ofRows
private theorem box27928_12_gram50_right_eq : splitChild? row27928Orientation.signs box27928_12_gram50_run0 0 0 1 9 (39374105817106) true = box27928_12_gram50_right := by decide +kernel

private def box27928_12_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_12_gram50_left.bind (run row27928Orientation.signs 32 0x9241942042b7b486b283b65384914231532194a0321063a964a8b398b983b953a062a891869184916491a391829192615261952194a02190b398a296a1968193b983b953a062439160919261903195212190))).map Grid.toRows)
private def box27928_12_gram51_run0 : Option (Grid 12) := box27928_12_gram51_run0Rows.map Grid.ofRows
private theorem box27928_12_gram51_run0_eq : (box27928_12_gram50_left.bind (run row27928Orientation.signs 32 0x9241942042b7b486b283b65384914231532194a0321063a964a8b398b983b953a062a891869184916491a391829192615261952194a02190b398a296a1968193b983b953a062439160919261903195212190)) = box27928_12_gram51_run0 := by decide +kernel

private def box27928_12_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_12_gram51_run0.bind (run row27928Orientation.signs 9 0x9241942042b7b486b283b653849142315321))).map Grid.toRows)
private def box27928_12_gram51_run32 : Option (Grid 12) := box27928_12_gram51_run32Rows.map Grid.ofRows
private theorem box27928_12_gram51_run32_eq : (box27928_12_gram51_run0.bind (run row27928Orientation.signs 9 0x9241942042b7b486b283b653849142315321)) = box27928_12_gram51_run32 := by decide +kernel

private theorem box27928_12_gram51_run : box27928_12_gram50_left.bind (run row27928Orientation.signs 41 0x9241942042b7b486b283b65384914231532194a0321063a964a8b398b983b953a062a891869184916491a391829192615261952194a02190b398a296a1968193b983b953a062439160919261903195212190) = box27928_12_gram51_run32 :=
  run_from_eq row27928Orientation.signs 32 9 0x9241942042b7b486b283b65384914231532194a0321063a964a8b398b983b953a062a891869184916491a391829192615261952194a02190b398a296a1968193b983b953a062439160919261903195212190 box27928_12_gram51_run0_eq (box27928_12_gram51_run32_eq)

def box27928_12_gram51 : Tree 12 := .close 41 0x9241942042b7b486b283b65384914231532194a0321063a964a8b398b983b953a062a891869184916491a391829192615261952194a02190b398a296a1968193b983b953a062439160919261903195212190
private theorem box27928_12_gram51_checked : box27928_12_gram51.checkToFrom row27928Orientation.signs (fun _ => false) box27928_12_gram50_left = true :=
  Tree.checkToFrom_close_eq box27928_12_gram51_run (by decide +kernel)

private def box27928_12_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_12_gram50_right.bind (run row27928Orientation.signs 6 0x903190212190912021969031))).map Grid.toRows)
private def box27928_12_gram52_run0 : Option (Grid 12) := box27928_12_gram52_run0Rows.map Grid.ofRows
private theorem box27928_12_gram52_run0_eq : (box27928_12_gram50_right.bind (run row27928Orientation.signs 6 0x903190212190912021969031)) = box27928_12_gram52_run0 := by decide +kernel

private theorem box27928_12_gram52_run : box27928_12_gram50_right.bind (run row27928Orientation.signs 6 0x903190212190912021969031) = box27928_12_gram52_run0 :=
  box27928_12_gram52_run0_eq

def box27928_12_gram52 : Tree 12 := .close 6 0x903190212190912021969031
private theorem box27928_12_gram52_checked : box27928_12_gram52.checkToFrom row27928Orientation.signs (fun _ => false) box27928_12_gram50_right = true :=
  Tree.checkToFrom_close_eq box27928_12_gram52_run (by decide +kernel)

def box27928_12_gram50 : Tree 12 := .split 18 0xb398b983b9539521b398b983b95352619521b398a2962196b953a2919561946192615261 1 9 (39374105817106) box27928_12_gram51 box27928_12_gram52
private theorem box27928_12_gram50_checked : box27928_12_gram50.checkToFrom row27928Orientation.signs (fun _ => false) box27928_12_gram46_right = true :=
  Tree.checkToFrom_split_eq box27928_12_gram50_run box27928_12_gram50_left_eq box27928_12_gram50_right_eq box27928_12_gram51_checked box27928_12_gram52_checked

def box27928_12_gram46 : Tree 12 := .split 6 0x841080918193862195212190 1 6 (111447167230518) box27928_12_gram47 box27928_12_gram50
private theorem box27928_12_gram46_checked : box27928_12_gram46.checkToFrom row27928Orientation.signs (fun _ => false) box27928_12_gram45_left = true :=
  Tree.checkToFrom_split_eq box27928_12_gram46_run box27928_12_gram46_left_eq box27928_12_gram46_right_eq box27928_12_gram47_checked box27928_12_gram50_checked

private def box27928_12_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_12_gram45_right.bind (run row27928Orientation.signs 32 0x32b7b386b6957364b983b283b953b6537382b3727632649143918621952194a0321063a9b3867364b283b653a352763286916491a391439182914091532194a0a1902190321063a9a596b386b68573646192b3827382a062a352764286916491a39143918291329140918561436192615261b25142316031862195218521532194a0a1902190321063a9a596a296a19661926092b182a062a3528691a391439182914091436192615261b25160319521532194a02190732095103210a596a296a196b2835263a19261926092b382a06282913291926160215021219095103210a29621968193a291926152619031952150212190))).map Grid.toRows)
private def box27928_12_gram53_run0 : Option (Grid 12) := box27928_12_gram53_run0Rows.map Grid.ofRows
private theorem box27928_12_gram53_run0_eq : (box27928_12_gram45_right.bind (run row27928Orientation.signs 32 0x32b7b386b6957364b983b283b953b6537382b3727632649143918621952194a0321063a9b3867364b283b653a352763286916491a391439182914091532194a0a1902190321063a9a596b386b68573646192b3827382a062a352764286916491a39143918291329140918561436192615261b25142316031862195218521532194a0a1902190321063a9a596a296a19661926092b182a062a3528691a391439182914091436192615261b25160319521532194a02190732095103210a596a296a196b2835263a19261926092b382a06282913291926160215021219095103210a29621968193a291926152619031952150212190)) = box27928_12_gram53_run0 := by decide +kernel

private def box27928_12_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_12_gram53_run0.bind (run row27928Orientation.signs 32 0x32b7b386b6957364b983b283b953b6537382b3727632649143918621952194a0321063a9b3867364b283b653a352763286916491a391439182914091532194a0a1902190321063a9a596b386b68573646192b3827382a062a352764286916491a39143918291329140918561436192615261b25142316031862195218521532194a0a1902190321063a9a596a296a19661926092b182a062a3528691a391439182914091436192615261b25160319521532194a0))).map Grid.toRows)
private def box27928_12_gram53_run32 : Option (Grid 12) := box27928_12_gram53_run32Rows.map Grid.ofRows
private theorem box27928_12_gram53_run32_eq : (box27928_12_gram53_run0.bind (run row27928Orientation.signs 32 0x32b7b386b6957364b983b283b953b6537382b3727632649143918621952194a0321063a9b3867364b283b653a352763286916491a391439182914091532194a0a1902190321063a9a596b386b68573646192b3827382a062a352764286916491a39143918291329140918561436192615261b25142316031862195218521532194a0a1902190321063a9a596a296a19661926092b182a062a3528691a391439182914091436192615261b25160319521532194a0)) = box27928_12_gram53_run32 := by decide +kernel

private def box27928_12_gram53_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_12_gram53_run32.bind (run row27928Orientation.signs 32 0x32b7b386b6957364b983b283b953b6537382b3727632649143918621952194a0321063a9b3867364b283b653a352763286916491a391439182914091532194a0a1902190321063a9a596b386b68573646192b3827382a062a352764286916491a39143918291329140918561436192615261b251))).map Grid.toRows)
private def box27928_12_gram53_run64 : Option (Grid 12) := box27928_12_gram53_run64Rows.map Grid.ofRows
private theorem box27928_12_gram53_run64_eq : (box27928_12_gram53_run32.bind (run row27928Orientation.signs 32 0x32b7b386b6957364b983b283b953b6537382b3727632649143918621952194a0321063a9b3867364b283b653a352763286916491a391439182914091532194a0a1902190321063a9a596b386b68573646192b3827382a062a352764286916491a39143918291329140918561436192615261b251)) = box27928_12_gram53_run64 := by decide +kernel

private def box27928_12_gram53_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_12_gram53_run64.bind (run row27928Orientation.signs 26 0x32b7b386b6957364b983b283b953b6537382b3727632649143918621952194a0321063a9b3867364b283b653a352763286916491))).map Grid.toRows)
private def box27928_12_gram53_run96 : Option (Grid 12) := box27928_12_gram53_run96Rows.map Grid.ofRows
private theorem box27928_12_gram53_run96_eq : (box27928_12_gram53_run64.bind (run row27928Orientation.signs 26 0x32b7b386b6957364b983b283b953b6537382b3727632649143918621952194a0321063a9b3867364b283b653a352763286916491)) = box27928_12_gram53_run96 := by decide +kernel

private theorem box27928_12_gram53_run : box27928_12_gram45_right.bind (run row27928Orientation.signs 122 0x32b7b386b6957364b983b283b953b6537382b3727632649143918621952194a0321063a9b3867364b283b653a352763286916491a391439182914091532194a0a1902190321063a9a596b386b68573646192b3827382a062a352764286916491a39143918291329140918561436192615261b25142316031862195218521532194a0a1902190321063a9a596a296a19661926092b182a062a3528691a391439182914091436192615261b25160319521532194a02190732095103210a596a296a196b2835263a19261926092b382a06282913291926160215021219095103210a29621968193a291926152619031952150212190) = box27928_12_gram53_run96 :=
  run_from_eq row27928Orientation.signs 32 90 0x32b7b386b6957364b983b283b953b6537382b3727632649143918621952194a0321063a9b3867364b283b653a352763286916491a391439182914091532194a0a1902190321063a9a596b386b68573646192b3827382a062a352764286916491a39143918291329140918561436192615261b25142316031862195218521532194a0a1902190321063a9a596a296a19661926092b182a062a3528691a391439182914091436192615261b25160319521532194a02190732095103210a596a296a196b2835263a19261926092b382a06282913291926160215021219095103210a29621968193a291926152619031952150212190 box27928_12_gram53_run0_eq (run_from_eq row27928Orientation.signs 32 58 0x32b7b386b6957364b983b283b953b6537382b3727632649143918621952194a0321063a9b3867364b283b653a352763286916491a391439182914091532194a0a1902190321063a9a596b386b68573646192b3827382a062a352764286916491a39143918291329140918561436192615261b25142316031862195218521532194a0a1902190321063a9a596a296a19661926092b182a062a3528691a391439182914091436192615261b25160319521532194a0 box27928_12_gram53_run32_eq (run_from_eq row27928Orientation.signs 32 26 0x32b7b386b6957364b983b283b953b6537382b3727632649143918621952194a0321063a9b3867364b283b653a352763286916491a391439182914091532194a0a1902190321063a9a596b386b68573646192b3827382a062a352764286916491a39143918291329140918561436192615261b251 box27928_12_gram53_run64_eq (box27928_12_gram53_run96_eq)))

def box27928_12_gram53 : Tree 12 := .close 122 0x32b7b386b6957364b983b283b953b6537382b3727632649143918621952194a0321063a9b3867364b283b653a352763286916491a391439182914091532194a0a1902190321063a9a596b386b68573646192b3827382a062a352764286916491a39143918291329140918561436192615261b25142316031862195218521532194a0a1902190321063a9a596a296a19661926092b182a062a3528691a391439182914091436192615261b25160319521532194a02190732095103210a596a296a196b2835263a19261926092b382a06282913291926160215021219095103210a29621968193a291926152619031952150212190
private theorem box27928_12_gram53_checked : box27928_12_gram53.checkToFrom row27928Orientation.signs (fun _ => false) box27928_12_gram45_right = true :=
  Tree.checkToFrom_close_eq box27928_12_gram53_run (by decide +kernel)

def box27928_12_gram45 : Tree 12 := .split 3 0xa19652616031 1 9 (48095594128445) box27928_12_gram46 box27928_12_gram53
private theorem box27928_12_gram45_checked : box27928_12_gram45.checkToFrom row27928Orientation.signs (fun _ => false) box27928_12_gram44_left = true :=
  Tree.checkToFrom_split_eq box27928_12_gram45_run box27928_12_gram45_left_eq box27928_12_gram45_right_eq box27928_12_gram46_checked box27928_12_gram53_checked

private def box27928_12_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_12_gram44_right.bind (run row27928Orientation.signs 1 0x2196))).map Grid.toRows)
private def box27928_12_gram54_run0 : Option (Grid 12) := box27928_12_gram54_run0Rows.map Grid.ofRows
private theorem box27928_12_gram54_run0_eq : (box27928_12_gram44_right.bind (run row27928Orientation.signs 1 0x2196)) = box27928_12_gram54_run0 := by decide +kernel

private theorem box27928_12_gram54_run : box27928_12_gram44_right.bind (run row27928Orientation.signs 1 0x2196) = box27928_12_gram54_run0 :=
  box27928_12_gram54_run0_eq

def box27928_12_gram54 : Tree 12 := .close 1 0x2196
private theorem box27928_12_gram54_checked : box27928_12_gram54.checkToFrom row27928Orientation.signs (fun _ => false) box27928_12_gram44_right = true :=
  Tree.checkToFrom_close_eq box27928_12_gram54_run (by decide +kernel)

def box27928_12_gram44 : Tree 12 := .split 2 0x82912190 1 6 (126937626964281) box27928_12_gram45 box27928_12_gram54
private theorem box27928_12_gram44_checked : box27928_12_gram44.checkToFrom row27928Orientation.signs (fun _ => false) box27928_12_gram43_left = true :=
  Tree.checkToFrom_split_eq box27928_12_gram44_run box27928_12_gram44_left_eq box27928_12_gram44_right_eq box27928_12_gram45_checked box27928_12_gram54_checked

private def box27928_12_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_12_gram43_right.bind (run row27928Orientation.signs 4 0x9210219691622190))).map Grid.toRows)
private def box27928_12_gram55_run0 : Option (Grid 12) := box27928_12_gram55_run0Rows.map Grid.ofRows
private theorem box27928_12_gram55_run0_eq : (box27928_12_gram43_right.bind (run row27928Orientation.signs 4 0x9210219691622190)) = box27928_12_gram55_run0 := by decide +kernel

private theorem box27928_12_gram55_run : box27928_12_gram43_right.bind (run row27928Orientation.signs 4 0x9210219691622190) = box27928_12_gram55_run0 :=
  box27928_12_gram55_run0_eq

def box27928_12_gram55 : Tree 12 := .close 4 0x9210219691622190
private theorem box27928_12_gram55_checked : box27928_12_gram55.checkToFrom row27928Orientation.signs (fun _ => false) box27928_12_gram43_right = true :=
  Tree.checkToFrom_close_eq box27928_12_gram55_run (by decide +kernel)

def box27928_12_gram43 : Tree 12 := .split 1 0xb165 1 9 (65538570751123) box27928_12_gram44 box27928_12_gram55
theorem box27928_12_gram43_checked : box27928_12_gram43.checkToFrom row27928Orientation.signs (fun _ => false) box27928_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box27928_12_gram43_run box27928_12_gram43_left_eq box27928_12_gram43_right_eq box27928_12_gram44_checked box27928_12_gram55_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
