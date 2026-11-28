module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23979Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23979Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23979 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23979_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23979Pattern row23979Cuts (206743370393976, 207482242207841)))).map Grid.toRows)
private def box23979_2_start : Option (Grid 12) := box23979_2_startRows.map Grid.ofRows
private theorem box23979_2_start_eq : (some (angleStart row23979Pattern row23979Cuts (206743370393976, 207482242207841))) = box23979_2_start := by decide +kernel

private def box23979_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23979_2_start.bind (run row23979Orientation.signs 32 0x324087b484327432405143215021324021402130742042537032405143215021324021304253405143215021324021304321324021304253405143215021324021304253432132402130321043212130321073a5a3957382214021303210))).map Grid.toRows)
private def box23979_2_gram0_run0 : Option (Grid 12) := box23979_2_gram0_run0Rows.map Grid.ofRows
private theorem box23979_2_gram0_run0_eq : (box23979_2_start.bind (run row23979Orientation.signs 32 0x324087b484327432405143215021324021402130742042537032405143215021324021304253405143215021324021304321324021304253405143215021324021304253432132402130321043212130321073a5a3957382214021303210)) = box23979_2_gram0_run0 := by decide +kernel

private def box23979_2_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23979_2_gram0_run0.bind (run row23979Orientation.signs 15 0x324087b48432743240514321502132402140213074204253703240514321))).map Grid.toRows)
private def box23979_2_gram0_run32 : Option (Grid 12) := box23979_2_gram0_run32Rows.map Grid.ofRows
private theorem box23979_2_gram0_run32_eq : (box23979_2_gram0_run0.bind (run row23979Orientation.signs 15 0x324087b48432743240514321502132402140213074204253703240514321)) = box23979_2_gram0_run32 := by decide +kernel

private theorem box23979_2_gram0_run : box23979_2_start.bind (run row23979Orientation.signs 47 0x324087b484327432405143215021324021402130742042537032405143215021324021304253405143215021324021304321324021304253405143215021324021304253432132402130321043212130321073a5a3957382214021303210) = box23979_2_gram0_run32 :=
  run_from_eq row23979Orientation.signs 32 15 0x324087b484327432405143215021324021402130742042537032405143215021324021304253405143215021324021304321324021304253405143215021324021304253432132402130321043212130321073a5a3957382214021303210 box23979_2_gram0_run0_eq (box23979_2_gram0_run32_eq)

private def box23979_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23979Orientation.signs box23979_2_gram0_run32 0 0 0 5 (174731228192238) false).map Grid.toRows)
private def box23979_2_gram0_left : Option (Grid 12) := box23979_2_gram0_leftRows.map Grid.ofRows
private theorem box23979_2_gram0_left_eq : splitChild? row23979Orientation.signs box23979_2_gram0_run32 0 0 0 5 (174731228192238) false = box23979_2_gram0_left := by decide +kernel

private def box23979_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23979Orientation.signs box23979_2_gram0_run32 0 0 0 5 (174731228192238) true).map Grid.toRows)
private def box23979_2_gram0_right : Option (Grid 12) := box23979_2_gram0_rightRows.map Grid.ofRows
private theorem box23979_2_gram0_right_eq : splitChild? row23979Orientation.signs box23979_2_gram0_run32 0 0 0 5 (174731228192238) true = box23979_2_gram0_right := by decide +kernel

private def box23979_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23979_2_gram0_left.bind (run row23979Orientation.signs 32 0xb382b372b281826132402130b2a74253a24373826152ba42813287b1b2818261405150213240214021307120612073a5a3954253a243605281327132703240514321502121505310))).map Grid.toRows)
private def box23979_2_gram1_run0 : Option (Grid 12) := box23979_2_gram1_run0Rows.map Grid.ofRows
private theorem box23979_2_gram1_run0_eq : (box23979_2_gram0_left.bind (run row23979Orientation.signs 32 0xb382b372b281826132402130b2a74253a24373826152ba42813287b1b2818261405150213240214021307120612073a5a3954253a243605281327132703240514321502121505310)) = box23979_2_gram1_run0 := by decide +kernel

private def box23979_2_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23979_2_gram1_run0.bind (run row23979Orientation.signs 4 0xb382b372b2818261))).map Grid.toRows)
private def box23979_2_gram1_run32 : Option (Grid 12) := box23979_2_gram1_run32Rows.map Grid.ofRows
private theorem box23979_2_gram1_run32_eq : (box23979_2_gram1_run0.bind (run row23979Orientation.signs 4 0xb382b372b2818261)) = box23979_2_gram1_run32 := by decide +kernel

private theorem box23979_2_gram1_run : box23979_2_gram0_left.bind (run row23979Orientation.signs 36 0xb382b372b281826132402130b2a74253a24373826152ba42813287b1b2818261405150213240214021307120612073a5a3954253a243605281327132703240514321502121505310) = box23979_2_gram1_run32 :=
  run_from_eq row23979Orientation.signs 32 4 0xb382b372b281826132402130b2a74253a24373826152ba42813287b1b2818261405150213240214021307120612073a5a3954253a243605281327132703240514321502121505310 box23979_2_gram1_run0_eq (box23979_2_gram1_run32_eq)

def box23979_2_gram1 : Tree 12 := .close 36 0xb382b372b281826132402130b2a74253a24373826152ba42813287b1b2818261405150213240214021307120612073a5a3954253a243605281327132703240514321502121505310
private theorem box23979_2_gram1_checked : box23979_2_gram1.checkToFrom row23979Orientation.signs (fun _ => false) box23979_2_gram0_left = true :=
  Tree.checkToFrom_close_eq box23979_2_gram1_run (by decide +kernel)

private def box23979_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23979_2_gram0_right.bind (run row23979Orientation.signs 32 0x97a57395a3759753a24373827532713287b197a573827532713287b17382713287b192437382713287b17382713287b1925342537382713287b173828132713287b13240213073828132713287b1b281432132402130712073828132703287b1432132402130712081327132703243213240213043213240214073a5a39540514321214021305310))).map Grid.toRows)
private def box23979_2_gram2_run0 : Option (Grid 12) := box23979_2_gram2_run0Rows.map Grid.ofRows
private theorem box23979_2_gram2_run0_eq : (box23979_2_gram0_right.bind (run row23979Orientation.signs 32 0x97a57395a3759753a24373827532713287b197a573827532713287b17382713287b192437382713287b17382713287b1925342537382713287b173828132713287b13240213073828132713287b1b281432132402130712073828132703287b1432132402130712081327132703243213240213043213240214073a5a39540514321214021305310)) = box23979_2_gram2_run0 := by decide +kernel

private def box23979_2_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23979_2_gram2_run0.bind (run row23979Orientation.signs 32 0x97a57395a3759753a24373827532713287b197a573827532713287b17382713287b192437382713287b17382713287b1925342537382713287b173828132713287b1324021307382))).map Grid.toRows)
private def box23979_2_gram2_run32 : Option (Grid 12) := box23979_2_gram2_run32Rows.map Grid.ofRows
private theorem box23979_2_gram2_run32_eq : (box23979_2_gram2_run0.bind (run row23979Orientation.signs 32 0x97a57395a3759753a24373827532713287b197a573827532713287b17382713287b192437382713287b17382713287b1925342537382713287b173828132713287b1324021307382)) = box23979_2_gram2_run32 := by decide +kernel

private def box23979_2_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23979_2_gram2_run32.bind (run row23979Orientation.signs 4 0x97a57395a3759753))).map Grid.toRows)
private def box23979_2_gram2_run64 : Option (Grid 12) := box23979_2_gram2_run64Rows.map Grid.ofRows
private theorem box23979_2_gram2_run64_eq : (box23979_2_gram2_run32.bind (run row23979Orientation.signs 4 0x97a57395a3759753)) = box23979_2_gram2_run64 := by decide +kernel

private theorem box23979_2_gram2_run : box23979_2_gram0_right.bind (run row23979Orientation.signs 68 0x97a57395a3759753a24373827532713287b197a573827532713287b17382713287b192437382713287b17382713287b1925342537382713287b173828132713287b13240213073828132713287b1b281432132402130712073828132703287b1432132402130712081327132703243213240213043213240214073a5a39540514321214021305310) = box23979_2_gram2_run64 :=
  run_from_eq row23979Orientation.signs 32 36 0x97a57395a3759753a24373827532713287b197a573827532713287b17382713287b192437382713287b17382713287b1925342537382713287b173828132713287b13240213073828132713287b1b281432132402130712073828132703287b1432132402130712081327132703243213240213043213240214073a5a39540514321214021305310 box23979_2_gram2_run0_eq (run_from_eq row23979Orientation.signs 32 4 0x97a57395a3759753a24373827532713287b197a573827532713287b17382713287b192437382713287b17382713287b1925342537382713287b173828132713287b1324021307382 box23979_2_gram2_run32_eq (box23979_2_gram2_run64_eq))

private def box23979_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23979Orientation.signs box23979_2_gram2_run64 0 0 0 5 (191106735200039) false).map Grid.toRows)
private def box23979_2_gram2_left : Option (Grid 12) := box23979_2_gram2_leftRows.map Grid.ofRows
private theorem box23979_2_gram2_left_eq : splitChild? row23979Orientation.signs box23979_2_gram2_run64 0 0 0 5 (191106735200039) false = box23979_2_gram2_left := by decide +kernel

private def box23979_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23979Orientation.signs box23979_2_gram2_run64 0 0 0 5 (191106735200039) true).map Grid.toRows)
private def box23979_2_gram2_right : Option (Grid 12) := box23979_2_gram2_rightRows.map Grid.ofRows
private theorem box23979_2_gram2_right_eq : splitChild? row23979Orientation.signs box23979_2_gram2_run64 0 0 0 5 (191106735200039) true = box23979_2_gram2_right := by decide +kernel

private def box23979_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23979_2_gram2_left.bind (run row23979Orientation.signs 32 0x8276876582b47693978376838573b27398634253b38273826352b3428732763285327532843287b18261762143216150324021406310b2a797a573a5a395a37571a4a243a143769273826052ba42753274328132713287b14051432121505310))).map Grid.toRows)
private def box23979_2_gram3_run0 : Option (Grid 12) := box23979_2_gram3_run0Rows.map Grid.ofRows
private theorem box23979_2_gram3_run0_eq : (box23979_2_gram2_left.bind (run row23979Orientation.signs 32 0x8276876582b47693978376838573b27398634253b38273826352b3428732763285327532843287b18261762143216150324021406310b2a797a573a5a395a37571a4a243a143769273826052ba42753274328132713287b14051432121505310)) = box23979_2_gram3_run0 := by decide +kernel

private def box23979_2_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23979_2_gram3_run0.bind (run row23979Orientation.signs 16 0x8276876582b47693978376838573b27398634253b38273826352b34287327632))).map Grid.toRows)
private def box23979_2_gram3_run32 : Option (Grid 12) := box23979_2_gram3_run32Rows.map Grid.ofRows
private theorem box23979_2_gram3_run32_eq : (box23979_2_gram3_run0.bind (run row23979Orientation.signs 16 0x8276876582b47693978376838573b27398634253b38273826352b34287327632)) = box23979_2_gram3_run32 := by decide +kernel

private theorem box23979_2_gram3_run : box23979_2_gram2_left.bind (run row23979Orientation.signs 48 0x8276876582b47693978376838573b27398634253b38273826352b3428732763285327532843287b18261762143216150324021406310b2a797a573a5a395a37571a4a243a143769273826052ba42753274328132713287b14051432121505310) = box23979_2_gram3_run32 :=
  run_from_eq row23979Orientation.signs 32 16 0x8276876582b47693978376838573b27398634253b38273826352b3428732763285327532843287b18261762143216150324021406310b2a797a573a5a395a37571a4a243a143769273826052ba42753274328132713287b14051432121505310 box23979_2_gram3_run0_eq (box23979_2_gram3_run32_eq)

def box23979_2_gram3 : Tree 12 := .close 48 0x8276876582b47693978376838573b27398634253b38273826352b3428732763285327532843287b18261762143216150324021406310b2a797a573a5a395a37571a4a243a143769273826052ba42753274328132713287b14051432121505310
private theorem box23979_2_gram3_checked : box23979_2_gram3.checkToFrom row23979Orientation.signs (fun _ => false) box23979_2_gram2_left = true :=
  Tree.checkToFrom_close_eq box23979_2_gram3_run (by decide +kernel)

private def box23979_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23979_2_gram2_right.bind (run row23979Orientation.signs 28 0x82b4b273425384b2b3827382b342843287b132404310b2a7829673a5987592534253a243ba4285327532713287b1b2814351405121505310))).map Grid.toRows)
private def box23979_2_gram4_run0 : Option (Grid 12) := box23979_2_gram4_run0Rows.map Grid.ofRows
private theorem box23979_2_gram4_run0_eq : (box23979_2_gram2_right.bind (run row23979Orientation.signs 28 0x82b4b273425384b2b3827382b342843287b132404310b2a7829673a5987592534253a243ba4285327532713287b1b2814351405121505310)) = box23979_2_gram4_run0 := by decide +kernel

private theorem box23979_2_gram4_run : box23979_2_gram2_right.bind (run row23979Orientation.signs 28 0x82b4b273425384b2b3827382b342843287b132404310b2a7829673a5987592534253a243ba4285327532713287b1b2814351405121505310) = box23979_2_gram4_run0 :=
  box23979_2_gram4_run0_eq

def box23979_2_gram4 : Tree 12 := .close 28 0x82b4b273425384b2b3827382b342843287b132404310b2a7829673a5987592534253a243ba4285327532713287b1b2814351405121505310
private theorem box23979_2_gram4_checked : box23979_2_gram4.checkToFrom row23979Orientation.signs (fun _ => false) box23979_2_gram2_right = true :=
  Tree.checkToFrom_close_eq box23979_2_gram4_run (by decide +kernel)

def box23979_2_gram2 : Tree 12 := .split 68 0x97a57395a3759753a24373827532713287b197a573827532713287b17382713287b192437382713287b17382713287b1925342537382713287b173828132713287b13240213073828132713287b1b281432132402130712073828132703287b1432132402130712081327132703243213240213043213240214073a5a39540514321214021305310 0 5 (191106735200039) box23979_2_gram3 box23979_2_gram4
private theorem box23979_2_gram2_checked : box23979_2_gram2.checkToFrom row23979Orientation.signs (fun _ => false) box23979_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box23979_2_gram2_run box23979_2_gram2_left_eq box23979_2_gram2_right_eq box23979_2_gram3_checked box23979_2_gram4_checked

def box23979_2_gram0 : Tree 12 := .split 47 0x324087b484327432405143215021324021402130742042537032405143215021324021304253405143215021324021304321324021304253405143215021324021304253432132402130321043212130321073a5a3957382214021303210 0 5 (174731228192238) box23979_2_gram1 box23979_2_gram2
private theorem box23979_2_gram0_checked : box23979_2_gram0.checkToFrom row23979Orientation.signs (fun _ => false) box23979_2_start = true :=
  Tree.checkToFrom_split_eq box23979_2_gram0_run box23979_2_gram0_left_eq box23979_2_gram0_right_eq box23979_2_gram1_checked box23979_2_gram2_checked

def box23979_2 : CoherenceTree 12 := .box box23979_2_gram0

theorem box23979_2_checked : box23979_2.withAngles row23979Pattern row23979Orientation.signs row23979Cuts
    (fun _ _ => false) (206743370393976, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23979Pattern) (s := row23979Orientation.signs) (cuts := row23979Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207482242207841)) (t := box23979_2_gram0)
    box23979_2_start_eq box23979_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
