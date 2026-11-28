module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part131.Row28716Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part131.Row28716Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 28716 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box28716_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row28716Pattern row28716Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box28716_3_start : Option (Grid 12) := box28716_3_startRows.map Grid.ofRows
private theorem box28716_3_start_eq : (some (angleStart row28716Pattern row28716Cuts (207482242207841, 207851678114774))) = box28716_3_start := by decide +kernel

private def box28716_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28716_3_start.bind (run row28716Orientation.signs 24 0x61a886916491762194a061a8a8538691829121908430321085ba61a8b1982197b1a5b9a391a3a853a153768194818671))).map Grid.toRows)
private def box28716_3_gram0_run0 : Option (Grid 12) := box28716_3_gram0_run0Rows.map Grid.ofRows
private theorem box28716_3_gram0_run0_eq : (box28716_3_start.bind (run row28716Orientation.signs 24 0x61a886916491762194a061a8a8538691829121908430321085ba61a8b1982197b1a5b9a391a3a853a153768194818671)) = box28716_3_gram0_run0 := by decide +kernel

private theorem box28716_3_gram0_run : box28716_3_start.bind (run row28716Orientation.signs 24 0x61a886916491762194a061a8a8538691829121908430321085ba61a8b1982197b1a5b9a391a3a853a153768194818671) = box28716_3_gram0_run0 :=
  box28716_3_gram0_run0_eq

private def box28716_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28716Orientation.signs box28716_3_gram0_run0 0 0 4 8 (-102452537955408) false).map Grid.toRows)
private def box28716_3_gram0_left : Option (Grid 12) := box28716_3_gram0_leftRows.map Grid.ofRows
private theorem box28716_3_gram0_left_eq : splitChild? row28716Orientation.signs box28716_3_gram0_run0 0 0 4 8 (-102452537955408) false = box28716_3_gram0_left := by decide +kernel

private def box28716_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28716Orientation.signs box28716_3_gram0_run0 0 0 4 8 (-102452537955408) true).map Grid.toRows)
private def box28716_3_gram0_right : Option (Grid 12) := box28716_3_gram0_rightRows.map Grid.ofRows
private theorem box28716_3_gram0_right_eq : splitChild? row28716Orientation.signs box28716_3_gram0_run0 0 0 4 8 (-102452537955408) true = box28716_3_gram0_right := by decide +kernel

private def box28716_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28716_3_gram0_left.bind (run row28716Orientation.signs 17 0x8476869376426342649163413241423194216421432132408430428743a554814381))).map Grid.toRows)
private def box28716_3_gram1_run0 : Option (Grid 12) := box28716_3_gram1_run0Rows.map Grid.ofRows
private theorem box28716_3_gram1_run0_eq : (box28716_3_gram0_left.bind (run row28716Orientation.signs 17 0x8476869376426342649163413241423194216421432132408430428743a554814381)) = box28716_3_gram1_run0 := by decide +kernel

private theorem box28716_3_gram1_run : box28716_3_gram0_left.bind (run row28716Orientation.signs 17 0x8476869376426342649163413241423194216421432132408430428743a554814381) = box28716_3_gram1_run0 :=
  box28716_3_gram1_run0_eq

def box28716_3_gram1 : Tree 12 := .close 17 0x8476869376426342649163413241423194216421432132408430428743a554814381
private theorem box28716_3_gram1_checked : box28716_3_gram1.checkToFrom row28716Orientation.signs (fun _ => false) box28716_3_gram0_left = true :=
  Tree.checkToFrom_close_eq box28716_3_gram1_run (by decide +kernel)

private def box28716_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28716_3_gram0_right.bind (run row28716Orientation.signs 8 0x43b2b287428782713210219771b4b784))).map Grid.toRows)
private def box28716_3_gram2_run0 : Option (Grid 12) := box28716_3_gram2_run0Rows.map Grid.ofRows
private theorem box28716_3_gram2_run0_eq : (box28716_3_gram0_right.bind (run row28716Orientation.signs 8 0x43b2b287428782713210219771b4b784)) = box28716_3_gram2_run0 := by decide +kernel

private theorem box28716_3_gram2_run : box28716_3_gram0_right.bind (run row28716Orientation.signs 8 0x43b2b287428782713210219771b4b784) = box28716_3_gram2_run0 :=
  box28716_3_gram2_run0_eq

private def box28716_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28716Orientation.signs box28716_3_gram2_run0 0 0 3 4 (121038762287435) false).map Grid.toRows)
private def box28716_3_gram2_left : Option (Grid 12) := box28716_3_gram2_leftRows.map Grid.ofRows
private theorem box28716_3_gram2_left_eq : splitChild? row28716Orientation.signs box28716_3_gram2_run0 0 0 3 4 (121038762287435) false = box28716_3_gram2_left := by decide +kernel

private def box28716_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28716Orientation.signs box28716_3_gram2_run0 0 0 3 4 (121038762287435) true).map Grid.toRows)
private def box28716_3_gram2_right : Option (Grid 12) := box28716_3_gram2_rightRows.map Grid.ofRows
private theorem box28716_3_gram2_right_eq : splitChild? row28716Orientation.signs box28716_3_gram2_run0 0 0 3 4 (121038762287435) true = box28716_3_gram2_right := by decide +kernel

private def box28716_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28716_3_gram2_left.bind (run row28716Orientation.signs 2 0x43a55431))).map Grid.toRows)
private def box28716_3_gram3_run0 : Option (Grid 12) := box28716_3_gram3_run0Rows.map Grid.ofRows
private theorem box28716_3_gram3_run0_eq : (box28716_3_gram2_left.bind (run row28716Orientation.signs 2 0x43a55431)) = box28716_3_gram3_run0 := by decide +kernel

private theorem box28716_3_gram3_run : box28716_3_gram2_left.bind (run row28716Orientation.signs 2 0x43a55431) = box28716_3_gram3_run0 :=
  box28716_3_gram3_run0_eq

private def box28716_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28716Orientation.signs box28716_3_gram3_run0 0 0 4 8 (-63429128409829) false).map Grid.toRows)
private def box28716_3_gram3_left : Option (Grid 12) := box28716_3_gram3_leftRows.map Grid.ofRows
private theorem box28716_3_gram3_left_eq : splitChild? row28716Orientation.signs box28716_3_gram3_run0 0 0 4 8 (-63429128409829) false = box28716_3_gram3_left := by decide +kernel

private def box28716_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28716Orientation.signs box28716_3_gram3_run0 0 0 4 8 (-63429128409829) true).map Grid.toRows)
private def box28716_3_gram3_right : Option (Grid 12) := box28716_3_gram3_rightRows.map Grid.ofRows
private theorem box28716_3_gram3_right_eq : splitChild? row28716Orientation.signs box28716_3_gram3_run0 0 0 4 8 (-63429128409829) true = box28716_3_gram3_right := by decide +kernel

private def box28716_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28716_3_gram3_left.bind (run row28716Orientation.signs 32 0x64a82197428771b4609491a3b198a1b5b9323210b1982197b28771b4b93282919271827197213210b198219771b4b932b198b287b9328291827132102197b28771b4b198b9328291827132102197b28771b42190b19891a394b8b784a184))).map Grid.toRows)
private def box28716_3_gram4_run0 : Option (Grid 12) := box28716_3_gram4_run0Rows.map Grid.ofRows
private theorem box28716_3_gram4_run0_eq : (box28716_3_gram3_left.bind (run row28716Orientation.signs 32 0x64a82197428771b4609491a3b198a1b5b9323210b1982197b28771b4b93282919271827197213210b198219771b4b932b198b287b9328291827132102197b28771b4b198b9328291827132102197b28771b42190b19891a394b8b784a184)) = box28716_3_gram4_run0 := by decide +kernel

private def box28716_3_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28716_3_gram4_run0.bind (run row28716Orientation.signs 15 0x64a82197428771b4609491a3b198a1b5b9323210b1982197b28771b4b932))).map Grid.toRows)
private def box28716_3_gram4_run32 : Option (Grid 12) := box28716_3_gram4_run32Rows.map Grid.ofRows
private theorem box28716_3_gram4_run32_eq : (box28716_3_gram4_run0.bind (run row28716Orientation.signs 15 0x64a82197428771b4609491a3b198a1b5b9323210b1982197b28771b4b932)) = box28716_3_gram4_run32 := by decide +kernel

private theorem box28716_3_gram4_run : box28716_3_gram3_left.bind (run row28716Orientation.signs 47 0x64a82197428771b4609491a3b198a1b5b9323210b1982197b28771b4b93282919271827197213210b198219771b4b932b198b287b9328291827132102197b28771b4b198b9328291827132102197b28771b42190b19891a394b8b784a184) = box28716_3_gram4_run32 :=
  run_from_eq row28716Orientation.signs 32 15 0x64a82197428771b4609491a3b198a1b5b9323210b1982197b28771b4b93282919271827197213210b198219771b4b932b198b287b9328291827132102197b28771b4b198b9328291827132102197b28771b42190b19891a394b8b784a184 box28716_3_gram4_run0_eq (box28716_3_gram4_run32_eq)

private def box28716_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28716Orientation.signs box28716_3_gram4_run32 0 0 3 4 (89813661401307) false).map Grid.toRows)
private def box28716_3_gram4_left : Option (Grid 12) := box28716_3_gram4_leftRows.map Grid.ofRows
private theorem box28716_3_gram4_left_eq : splitChild? row28716Orientation.signs box28716_3_gram4_run32 0 0 3 4 (89813661401307) false = box28716_3_gram4_left := by decide +kernel

private def box28716_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28716Orientation.signs box28716_3_gram4_run32 0 0 3 4 (89813661401307) true).map Grid.toRows)
private def box28716_3_gram4_right : Option (Grid 12) := box28716_3_gram4_rightRows.map Grid.ofRows
private theorem box28716_3_gram4_right_eq : splitChild? row28716Orientation.signs box28716_3_gram4_run32 0 0 3 4 (89813661401307) true = box28716_3_gram4_right := by decide +kernel

private def box28716_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28716_3_gram4_left.bind (run row28716Orientation.signs 9 0x827484934293948394328291948121903210))).map Grid.toRows)
private def box28716_3_gram5_run0 : Option (Grid 12) := box28716_3_gram5_run0Rows.map Grid.ofRows
private theorem box28716_3_gram5_run0_eq : (box28716_3_gram4_left.bind (run row28716Orientation.signs 9 0x827484934293948394328291948121903210)) = box28716_3_gram5_run0 := by decide +kernel

private theorem box28716_3_gram5_run : box28716_3_gram4_left.bind (run row28716Orientation.signs 9 0x827484934293948394328291948121903210) = box28716_3_gram5_run0 :=
  box28716_3_gram5_run0_eq

def box28716_3_gram5 : Tree 12 := .close 9 0x827484934293948394328291948121903210
private theorem box28716_3_gram5_checked : box28716_3_gram5.checkToFrom row28716Orientation.signs (fun _ => false) box28716_3_gram4_left = true :=
  Tree.checkToFrom_close_eq box28716_3_gram5_run (by decide +kernel)

private def box28716_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28716_3_gram4_right.bind (run row28716Orientation.signs 26 0x946264904290947097409240942064a842877094907494a370929072704260428691829170919481927142314031972121903210))).map Grid.toRows)
private def box28716_3_gram6_run0 : Option (Grid 12) := box28716_3_gram6_run0Rows.map Grid.ofRows
private theorem box28716_3_gram6_run0_eq : (box28716_3_gram4_right.bind (run row28716Orientation.signs 26 0x946264904290947097409240942064a842877094907494a370929072704260428691829170919481927142314031972121903210)) = box28716_3_gram6_run0 := by decide +kernel

private theorem box28716_3_gram6_run : box28716_3_gram4_right.bind (run row28716Orientation.signs 26 0x946264904290947097409240942064a842877094907494a370929072704260428691829170919481927142314031972121903210) = box28716_3_gram6_run0 :=
  box28716_3_gram6_run0_eq

def box28716_3_gram6 : Tree 12 := .close 26 0x946264904290947097409240942064a842877094907494a370929072704260428691829170919481927142314031972121903210
private theorem box28716_3_gram6_checked : box28716_3_gram6.checkToFrom row28716Orientation.signs (fun _ => false) box28716_3_gram4_right = true :=
  Tree.checkToFrom_close_eq box28716_3_gram6_run (by decide +kernel)

def box28716_3_gram4 : Tree 12 := .split 47 0x64a82197428771b4609491a3b198a1b5b9323210b1982197b28771b4b93282919271827197213210b198219771b4b932b198b287b9328291827132102197b28771b4b198b9328291827132102197b28771b42190b19891a394b8b784a184 3 4 (89813661401307) box28716_3_gram5 box28716_3_gram6
private theorem box28716_3_gram4_checked : box28716_3_gram4.checkToFrom row28716Orientation.signs (fun _ => false) box28716_3_gram3_left = true :=
  Tree.checkToFrom_split_eq box28716_3_gram4_run box28716_3_gram4_left_eq box28716_3_gram4_right_eq box28716_3_gram5_checked box28716_3_gram6_checked

private def box28716_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28716_3_gram3_right.bind (run row28716Orientation.signs 1 0xb784))).map Grid.toRows)
private def box28716_3_gram7_run0 : Option (Grid 12) := box28716_3_gram7_run0Rows.map Grid.ofRows
private theorem box28716_3_gram7_run0_eq : (box28716_3_gram3_right.bind (run row28716Orientation.signs 1 0xb784)) = box28716_3_gram7_run0 := by decide +kernel

private theorem box28716_3_gram7_run : box28716_3_gram3_right.bind (run row28716Orientation.signs 1 0xb784) = box28716_3_gram7_run0 :=
  box28716_3_gram7_run0_eq

def box28716_3_gram7 : Tree 12 := .close 1 0xb784
private theorem box28716_3_gram7_checked : box28716_3_gram7.checkToFrom row28716Orientation.signs (fun _ => false) box28716_3_gram3_right = true :=
  Tree.checkToFrom_close_eq box28716_3_gram7_run (by decide +kernel)

def box28716_3_gram3 : Tree 12 := .split 2 0x43a55431 4 8 (-63429128409829) box28716_3_gram4 box28716_3_gram7
private theorem box28716_3_gram3_checked : box28716_3_gram3.checkToFrom row28716Orientation.signs (fun _ => false) box28716_3_gram2_left = true :=
  Tree.checkToFrom_split_eq box28716_3_gram3_run box28716_3_gram3_left_eq box28716_3_gram3_right_eq box28716_3_gram4_checked box28716_3_gram7_checked

private def box28716_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28716_3_gram2_right.bind (run row28716Orientation.signs 32 0x724142317190219091204297219792a6a2967194a28491a3a14384b243b27092947284729072704282917091409192718271a2314231972194a02190a940321042972197b287719491a3b243a14343b29472829140914231972194a02190321042972197b28771b491a3a983a853b243a14343b29472827153414231403194a021903210b198219754b391a3a14343b2423140319430))).map Grid.toRows)
private def box28716_3_gram8_run0 : Option (Grid 12) := box28716_3_gram8_run0Rows.map Grid.ofRows
private theorem box28716_3_gram8_run0_eq : (box28716_3_gram2_right.bind (run row28716Orientation.signs 32 0x724142317190219091204297219792a6a2967194a28491a3a14384b243b27092947284729072704282917091409192718271a2314231972194a02190a940321042972197b287719491a3b243a14343b29472829140914231972194a02190321042972197b28771b491a3a983a853b243a14343b29472827153414231403194a021903210b198219754b391a3a14343b2423140319430)) = box28716_3_gram8_run0 := by decide +kernel

private def box28716_3_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28716_3_gram8_run0.bind (run row28716Orientation.signs 32 0x724142317190219091204297219792a6a2967194a28491a3a14384b243b27092947284729072704282917091409192718271a2314231972194a02190a940321042972197b287719491a3b243a14343b2947282914091))).map Grid.toRows)
private def box28716_3_gram8_run32 : Option (Grid 12) := box28716_3_gram8_run32Rows.map Grid.ofRows
private theorem box28716_3_gram8_run32_eq : (box28716_3_gram8_run0.bind (run row28716Orientation.signs 32 0x724142317190219091204297219792a6a2967194a28491a3a14384b243b27092947284729072704282917091409192718271a2314231972194a02190a940321042972197b287719491a3b243a14343b2947282914091)) = box28716_3_gram8_run32 := by decide +kernel

private def box28716_3_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28716_3_gram8_run32.bind (run row28716Orientation.signs 11 0x724142317190219091204297219792a6a2967194a284))).map Grid.toRows)
private def box28716_3_gram8_run64 : Option (Grid 12) := box28716_3_gram8_run64Rows.map Grid.ofRows
private theorem box28716_3_gram8_run64_eq : (box28716_3_gram8_run32.bind (run row28716Orientation.signs 11 0x724142317190219091204297219792a6a2967194a284)) = box28716_3_gram8_run64 := by decide +kernel

private theorem box28716_3_gram8_run : box28716_3_gram2_right.bind (run row28716Orientation.signs 75 0x724142317190219091204297219792a6a2967194a28491a3a14384b243b27092947284729072704282917091409192718271a2314231972194a02190a940321042972197b287719491a3b243a14343b29472829140914231972194a02190321042972197b28771b491a3a983a853b243a14343b29472827153414231403194a021903210b198219754b391a3a14343b2423140319430) = box28716_3_gram8_run64 :=
  run_from_eq row28716Orientation.signs 32 43 0x724142317190219091204297219792a6a2967194a28491a3a14384b243b27092947284729072704282917091409192718271a2314231972194a02190a940321042972197b287719491a3b243a14343b29472829140914231972194a02190321042972197b28771b491a3a983a853b243a14343b29472827153414231403194a021903210b198219754b391a3a14343b2423140319430 box28716_3_gram8_run0_eq (run_from_eq row28716Orientation.signs 32 11 0x724142317190219091204297219792a6a2967194a28491a3a14384b243b27092947284729072704282917091409192718271a2314231972194a02190a940321042972197b287719491a3b243a14343b2947282914091 box28716_3_gram8_run32_eq (box28716_3_gram8_run64_eq))

def box28716_3_gram8 : Tree 12 := .close 75 0x724142317190219091204297219792a6a2967194a28491a3a14384b243b27092947284729072704282917091409192718271a2314231972194a02190a940321042972197b287719491a3b243a14343b29472829140914231972194a02190321042972197b28771b491a3a983a853b243a14343b29472827153414231403194a021903210b198219754b391a3a14343b2423140319430
private theorem box28716_3_gram8_checked : box28716_3_gram8.checkToFrom row28716Orientation.signs (fun _ => false) box28716_3_gram2_right = true :=
  Tree.checkToFrom_close_eq box28716_3_gram8_run (by decide +kernel)

def box28716_3_gram2 : Tree 12 := .split 8 0x43b2b287428782713210219771b4b784 3 4 (121038762287435) box28716_3_gram3 box28716_3_gram8
private theorem box28716_3_gram2_checked : box28716_3_gram2.checkToFrom row28716Orientation.signs (fun _ => false) box28716_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box28716_3_gram2_run box28716_3_gram2_left_eq box28716_3_gram2_right_eq box28716_3_gram3_checked box28716_3_gram8_checked

def box28716_3_gram0 : Tree 12 := .split 24 0x61a886916491762194a061a8a8538691829121908430321085ba61a8b1982197b1a5b9a391a3a853a153768194818671 4 8 (-102452537955408) box28716_3_gram1 box28716_3_gram2
private theorem box28716_3_gram0_checked : box28716_3_gram0.checkToFrom row28716Orientation.signs (fun _ => false) box28716_3_start = true :=
  Tree.checkToFrom_split_eq box28716_3_gram0_run box28716_3_gram0_left_eq box28716_3_gram0_right_eq box28716_3_gram1_checked box28716_3_gram2_checked

def box28716_3 : CoherenceTree 12 := .box box28716_3_gram0

theorem box28716_3_checked : box28716_3.withAngles row28716Pattern row28716Orientation.signs row28716Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row28716Pattern) (s := row28716Orientation.signs) (cuts := row28716Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box28716_3_gram0)
    box28716_3_start_eq box28716_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
