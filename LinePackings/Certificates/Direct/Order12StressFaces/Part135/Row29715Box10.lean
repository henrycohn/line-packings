module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29715Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row29715Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 29715 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box29715_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row29715Pattern row29715Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box29715_10_start : Option (Grid 12) := box29715_10_startRows.map Grid.ofRows
private theorem box29715_10_start_eq : (some (angleStart row29715Pattern row29715Cuts (207851678114774, 208221114021707))) = box29715_10_start := by decide +kernel

private def box29715_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_10_start.bind (run row29715Orientation.signs 2 0x43919486))).map Grid.toRows)
private def box29715_10_gram0_run0 : Option (Grid 12) := box29715_10_gram0_run0Rows.map Grid.ofRows
private theorem box29715_10_gram0_run0_eq : (box29715_10_start.bind (run row29715Orientation.signs 2 0x43919486)) = box29715_10_gram0_run0 := by decide +kernel

private theorem box29715_10_gram0_run : box29715_10_start.bind (run row29715Orientation.signs 2 0x43919486) = box29715_10_gram0_run0 :=
  box29715_10_gram0_run0_eq

private def box29715_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_10_gram0_run0 0 0 2 4 (-108511167110628) false).map Grid.toRows)
private def box29715_10_gram0_left : Option (Grid 12) := box29715_10_gram0_leftRows.map Grid.ofRows
private theorem box29715_10_gram0_left_eq : splitChild? row29715Orientation.signs box29715_10_gram0_run0 0 0 2 4 (-108511167110628) false = box29715_10_gram0_left := by decide +kernel

private def box29715_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_10_gram0_run0 0 0 2 4 (-108511167110628) true).map Grid.toRows)
private def box29715_10_gram0_right : Option (Grid 12) := box29715_10_gram0_rightRows.map Grid.ofRows
private theorem box29715_10_gram0_right_eq : splitChild? row29715Orientation.signs box29715_10_gram0_run0 0 0 2 4 (-108511167110628) true = box29715_10_gram0_right := by decide +kernel

private def box29715_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_10_gram0_left.bind (run row29715Orientation.signs 1 0x2140))).map Grid.toRows)
private def box29715_10_gram1_run0 : Option (Grid 12) := box29715_10_gram1_run0Rows.map Grid.ofRows
private theorem box29715_10_gram1_run0_eq : (box29715_10_gram0_left.bind (run row29715Orientation.signs 1 0x2140)) = box29715_10_gram1_run0 := by decide +kernel

private theorem box29715_10_gram1_run : box29715_10_gram0_left.bind (run row29715Orientation.signs 1 0x2140) = box29715_10_gram1_run0 :=
  box29715_10_gram1_run0_eq

private def box29715_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_10_gram1_run0 0 0 1 2 (82011930634994) false).map Grid.toRows)
private def box29715_10_gram1_left : Option (Grid 12) := box29715_10_gram1_leftRows.map Grid.ofRows
private theorem box29715_10_gram1_left_eq : splitChild? row29715Orientation.signs box29715_10_gram1_run0 0 0 1 2 (82011930634994) false = box29715_10_gram1_left := by decide +kernel

private def box29715_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_10_gram1_run0 0 0 1 2 (82011930634994) true).map Grid.toRows)
private def box29715_10_gram1_right : Option (Grid 12) := box29715_10_gram1_rightRows.map Grid.ofRows
private theorem box29715_10_gram1_right_eq : splitChild? row29715Orientation.signs box29715_10_gram1_run0 0 0 1 2 (82011930634994) true = box29715_10_gram1_right := by decide +kernel

private def box29715_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_10_gram1_left.bind (run row29715Orientation.signs 1 0x4251))).map Grid.toRows)
private def box29715_10_gram2_run0 : Option (Grid 12) := box29715_10_gram2_run0Rows.map Grid.ofRows
private theorem box29715_10_gram2_run0_eq : (box29715_10_gram1_left.bind (run row29715Orientation.signs 1 0x4251)) = box29715_10_gram2_run0 := by decide +kernel

private theorem box29715_10_gram2_run : box29715_10_gram1_left.bind (run row29715Orientation.signs 1 0x4251) = box29715_10_gram2_run0 :=
  box29715_10_gram2_run0_eq

private def box29715_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_10_gram2_run0 0 0 2 4 (-138512595240339) false).map Grid.toRows)
private def box29715_10_gram2_left : Option (Grid 12) := box29715_10_gram2_leftRows.map Grid.ofRows
private theorem box29715_10_gram2_left_eq : splitChild? row29715Orientation.signs box29715_10_gram2_run0 0 0 2 4 (-138512595240339) false = box29715_10_gram2_left := by decide +kernel

private def box29715_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_10_gram2_run0 0 0 2 4 (-138512595240339) true).map Grid.toRows)
private def box29715_10_gram2_right : Option (Grid 12) := box29715_10_gram2_rightRows.map Grid.ofRows
private theorem box29715_10_gram2_right_eq : splitChild? row29715Orientation.signs box29715_10_gram2_run0 0 0 2 4 (-138512595240339) true = box29715_10_gram2_right := by decide +kernel

private def box29715_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_10_gram2_left.bind (run row29715Orientation.signs 5 0x97848742614260425042))).map Grid.toRows)
private def box29715_10_gram3_run0 : Option (Grid 12) := box29715_10_gram3_run0Rows.map Grid.ofRows
private theorem box29715_10_gram3_run0_eq : (box29715_10_gram2_left.bind (run row29715Orientation.signs 5 0x97848742614260425042)) = box29715_10_gram3_run0 := by decide +kernel

private theorem box29715_10_gram3_run : box29715_10_gram2_left.bind (run row29715Orientation.signs 5 0x97848742614260425042) = box29715_10_gram3_run0 :=
  box29715_10_gram3_run0_eq

private def box29715_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_10_gram3_run0 0 0 1 2 (53753950520046) false).map Grid.toRows)
private def box29715_10_gram3_left : Option (Grid 12) := box29715_10_gram3_leftRows.map Grid.ofRows
private theorem box29715_10_gram3_left_eq : splitChild? row29715Orientation.signs box29715_10_gram3_run0 0 0 1 2 (53753950520046) false = box29715_10_gram3_left := by decide +kernel

private def box29715_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_10_gram3_run0 0 0 1 2 (53753950520046) true).map Grid.toRows)
private def box29715_10_gram3_right : Option (Grid 12) := box29715_10_gram3_rightRows.map Grid.ofRows
private theorem box29715_10_gram3_right_eq : splitChild? row29715Orientation.signs box29715_10_gram3_run0 0 0 1 2 (53753950520046) true = box29715_10_gram3_right := by decide +kernel

private def box29715_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_10_gram3_left.bind (run row29715Orientation.signs 8 0x81548521815485218572874242515241))).map Grid.toRows)
private def box29715_10_gram4_run0 : Option (Grid 12) := box29715_10_gram4_run0Rows.map Grid.ofRows
private theorem box29715_10_gram4_run0_eq : (box29715_10_gram3_left.bind (run row29715Orientation.signs 8 0x81548521815485218572874242515241)) = box29715_10_gram4_run0 := by decide +kernel

private theorem box29715_10_gram4_run : box29715_10_gram3_left.bind (run row29715Orientation.signs 8 0x81548521815485218572874242515241) = box29715_10_gram4_run0 :=
  box29715_10_gram4_run0_eq

private def box29715_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_10_gram4_run0 0 0 1 2 (39624960462572) false).map Grid.toRows)
private def box29715_10_gram4_left : Option (Grid 12) := box29715_10_gram4_leftRows.map Grid.ofRows
private theorem box29715_10_gram4_left_eq : splitChild? row29715Orientation.signs box29715_10_gram4_run0 0 0 1 2 (39624960462572) false = box29715_10_gram4_left := by decide +kernel

private def box29715_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_10_gram4_run0 0 0 1 2 (39624960462572) true).map Grid.toRows)
private def box29715_10_gram4_right : Option (Grid 12) := box29715_10_gram4_rightRows.map Grid.ofRows
private theorem box29715_10_gram4_right_eq : splitChild? row29715Orientation.signs box29715_10_gram4_run0 0 0 1 2 (39624960462572) true = box29715_10_gram4_right := by decide +kernel

private def box29715_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_10_gram4_left.bind (run row29715Orientation.signs 32 0x908696b59084608496738673957390738073976394636453754373824382706280b1b89197813281b82195218370437073ba83b963873275b36575848154b793768385737382b0627062913280b1b891b29197819281b82173ba83b96397837532757584815497a376837382b062a95271529132b7819781b28192814371b821952185218321b02173ba83b9a275758481549132b891b291b7819281b8218521b3658154b891b291928140518521532150216310b265b165768480748154718285727152874242515241852161203210))).map Grid.toRows)
private def box29715_10_gram5_run0 : Option (Grid 12) := box29715_10_gram5_run0Rows.map Grid.ofRows
private theorem box29715_10_gram5_run0_eq : (box29715_10_gram4_left.bind (run row29715Orientation.signs 32 0x908696b59084608496738673957390738073976394636453754373824382706280b1b89197813281b82195218370437073ba83b963873275b36575848154b793768385737382b0627062913280b1b891b29197819281b82173ba83b96397837532757584815497a376837382b062a95271529132b7819781b28192814371b821952185218321b02173ba83b9a275758481549132b891b291b7819281b8218521b3658154b891b291928140518521532150216310b265b165768480748154718285727152874242515241852161203210)) = box29715_10_gram5_run0 := by decide +kernel

private def box29715_10_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_10_gram5_run0.bind (run row29715Orientation.signs 32 0x908696b59084608496738673957390738073976394636453754373824382706280b1b89197813281b82195218370437073ba83b963873275b36575848154b793768385737382b0627062913280b1b891b29197819281b82173ba83b96397837532757584815497a376837382b062a95271529132b7819781b28192814371b821952185218321b02173ba83b9a2757584))).map Grid.toRows)
private def box29715_10_gram5_run32 : Option (Grid 12) := box29715_10_gram5_run32Rows.map Grid.ofRows
private theorem box29715_10_gram5_run32_eq : (box29715_10_gram5_run0.bind (run row29715Orientation.signs 32 0x908696b59084608496738673957390738073976394636453754373824382706280b1b89197813281b82195218370437073ba83b963873275b36575848154b793768385737382b0627062913280b1b891b29197819281b82173ba83b96397837532757584815497a376837382b062a95271529132b7819781b28192814371b821952185218321b02173ba83b9a2757584)) = box29715_10_gram5_run32 := by decide +kernel

private def box29715_10_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_10_gram5_run32.bind (run row29715Orientation.signs 32 0x908696b59084608496738673957390738073976394636453754373824382706280b1b89197813281b82195218370437073ba83b963873275b36575848154b793768385737382b0627062913280b1b891))).map Grid.toRows)
private def box29715_10_gram5_run64 : Option (Grid 12) := box29715_10_gram5_run64Rows.map Grid.ofRows
private theorem box29715_10_gram5_run64_eq : (box29715_10_gram5_run32.bind (run row29715Orientation.signs 32 0x908696b59084608496738673957390738073976394636453754373824382706280b1b89197813281b82195218370437073ba83b963873275b36575848154b793768385737382b0627062913280b1b891)) = box29715_10_gram5_run64 := by decide +kernel

private def box29715_10_gram5_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_10_gram5_run64.bind (run row29715Orientation.signs 8 0x908696b5908460849673867395739073))).map Grid.toRows)
private def box29715_10_gram5_run96 : Option (Grid 12) := box29715_10_gram5_run96Rows.map Grid.ofRows
private theorem box29715_10_gram5_run96_eq : (box29715_10_gram5_run64.bind (run row29715Orientation.signs 8 0x908696b5908460849673867395739073)) = box29715_10_gram5_run96 := by decide +kernel

private theorem box29715_10_gram5_run : box29715_10_gram4_left.bind (run row29715Orientation.signs 104 0x908696b59084608496738673957390738073976394636453754373824382706280b1b89197813281b82195218370437073ba83b963873275b36575848154b793768385737382b0627062913280b1b891b29197819281b82173ba83b96397837532757584815497a376837382b062a95271529132b7819781b28192814371b821952185218321b02173ba83b9a275758481549132b891b291b7819281b8218521b3658154b891b291928140518521532150216310b265b165768480748154718285727152874242515241852161203210) = box29715_10_gram5_run96 :=
  run_from_eq row29715Orientation.signs 32 72 0x908696b59084608496738673957390738073976394636453754373824382706280b1b89197813281b82195218370437073ba83b963873275b36575848154b793768385737382b0627062913280b1b891b29197819281b82173ba83b96397837532757584815497a376837382b062a95271529132b7819781b28192814371b821952185218321b02173ba83b9a275758481549132b891b291b7819281b8218521b3658154b891b291928140518521532150216310b265b165768480748154718285727152874242515241852161203210 box29715_10_gram5_run0_eq (run_from_eq row29715Orientation.signs 32 40 0x908696b59084608496738673957390738073976394636453754373824382706280b1b89197813281b82195218370437073ba83b963873275b36575848154b793768385737382b0627062913280b1b891b29197819281b82173ba83b96397837532757584815497a376837382b062a95271529132b7819781b28192814371b821952185218321b02173ba83b9a2757584 box29715_10_gram5_run32_eq (run_from_eq row29715Orientation.signs 32 8 0x908696b59084608496738673957390738073976394636453754373824382706280b1b89197813281b82195218370437073ba83b963873275b36575848154b793768385737382b0627062913280b1b891 box29715_10_gram5_run64_eq (box29715_10_gram5_run96_eq)))

def box29715_10_gram5 : Tree 12 := .close 104 0x908696b59084608496738673957390738073976394636453754373824382706280b1b89197813281b82195218370437073ba83b963873275b36575848154b793768385737382b0627062913280b1b891b29197819281b82173ba83b96397837532757584815497a376837382b062a95271529132b7819781b28192814371b821952185218321b02173ba83b9a275758481549132b891b291b7819281b8218521b3658154b891b291928140518521532150216310b265b165768480748154718285727152874242515241852161203210
private theorem box29715_10_gram5_checked : box29715_10_gram5.checkToFrom row29715Orientation.signs (fun _ => false) box29715_10_gram4_left = true :=
  Tree.checkToFrom_close_eq box29715_10_gram5_run (by decide +kernel)

private def box29715_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_10_gram4_right.bind (run row29715Orientation.signs 8 0x705475a3735240515241532150213210))).map Grid.toRows)
private def box29715_10_gram6_run0 : Option (Grid 12) := box29715_10_gram6_run0Rows.map Grid.ofRows
private theorem box29715_10_gram6_run0_eq : (box29715_10_gram4_right.bind (run row29715Orientation.signs 8 0x705475a3735240515241532150213210)) = box29715_10_gram6_run0 := by decide +kernel

private theorem box29715_10_gram6_run : box29715_10_gram4_right.bind (run row29715Orientation.signs 8 0x705475a3735240515241532150213210) = box29715_10_gram6_run0 :=
  box29715_10_gram6_run0_eq

def box29715_10_gram6 : Tree 12 := .close 8 0x705475a3735240515241532150213210
private theorem box29715_10_gram6_checked : box29715_10_gram6.checkToFrom row29715Orientation.signs (fun _ => false) box29715_10_gram4_right = true :=
  Tree.checkToFrom_close_eq box29715_10_gram6_run (by decide +kernel)

def box29715_10_gram4 : Tree 12 := .split 8 0x81548521815485218572874242515241 1 2 (39624960462572) box29715_10_gram5 box29715_10_gram6
private theorem box29715_10_gram4_checked : box29715_10_gram4.checkToFrom row29715Orientation.signs (fun _ => false) box29715_10_gram3_left = true :=
  Tree.checkToFrom_split_eq box29715_10_gram4_run box29715_10_gram4_left_eq box29715_10_gram4_right_eq box29715_10_gram5_checked box29715_10_gram6_checked

private def box29715_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_10_gram3_right.bind (run row29715Orientation.signs 2 0x52415210))).map Grid.toRows)
private def box29715_10_gram7_run0 : Option (Grid 12) := box29715_10_gram7_run0Rows.map Grid.ofRows
private theorem box29715_10_gram7_run0_eq : (box29715_10_gram3_right.bind (run row29715Orientation.signs 2 0x52415210)) = box29715_10_gram7_run0 := by decide +kernel

private theorem box29715_10_gram7_run : box29715_10_gram3_right.bind (run row29715Orientation.signs 2 0x52415210) = box29715_10_gram7_run0 :=
  box29715_10_gram7_run0_eq

def box29715_10_gram7 : Tree 12 := .close 2 0x52415210
private theorem box29715_10_gram7_checked : box29715_10_gram7.checkToFrom row29715Orientation.signs (fun _ => false) box29715_10_gram3_right = true :=
  Tree.checkToFrom_close_eq box29715_10_gram7_run (by decide +kernel)

def box29715_10_gram3 : Tree 12 := .split 5 0x97848742614260425042 1 2 (53753950520046) box29715_10_gram4 box29715_10_gram7
private theorem box29715_10_gram3_checked : box29715_10_gram3.checkToFrom row29715Orientation.signs (fun _ => false) box29715_10_gram2_left = true :=
  Tree.checkToFrom_split_eq box29715_10_gram3_run box29715_10_gram3_left_eq box29715_10_gram3_right_eq box29715_10_gram4_checked box29715_10_gram7_checked

private def box29715_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_10_gram2_right.bind (run row29715Orientation.signs 1 0x8742))).map Grid.toRows)
private def box29715_10_gram8_run0 : Option (Grid 12) := box29715_10_gram8_run0Rows.map Grid.ofRows
private theorem box29715_10_gram8_run0_eq : (box29715_10_gram2_right.bind (run row29715Orientation.signs 1 0x8742)) = box29715_10_gram8_run0 := by decide +kernel

private theorem box29715_10_gram8_run : box29715_10_gram2_right.bind (run row29715Orientation.signs 1 0x8742) = box29715_10_gram8_run0 :=
  box29715_10_gram8_run0_eq

private def box29715_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_10_gram8_run0 0 0 1 2 (53753950520046) false).map Grid.toRows)
private def box29715_10_gram8_left : Option (Grid 12) := box29715_10_gram8_leftRows.map Grid.ofRows
private theorem box29715_10_gram8_left_eq : splitChild? row29715Orientation.signs box29715_10_gram8_run0 0 0 1 2 (53753950520046) false = box29715_10_gram8_left := by decide +kernel

private def box29715_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_10_gram8_run0 0 0 1 2 (53753950520046) true).map Grid.toRows)
private def box29715_10_gram8_right : Option (Grid 12) := box29715_10_gram8_rightRows.map Grid.ofRows
private theorem box29715_10_gram8_right_eq : splitChild? row29715Orientation.signs box29715_10_gram8_run0 0 0 1 2 (53753950520046) true = box29715_10_gram8_right := by decide +kernel

private def box29715_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_10_gram8_left.bind (run row29715Orientation.signs 1 0x3210))).map Grid.toRows)
private def box29715_10_gram9_run0 : Option (Grid 12) := box29715_10_gram9_run0Rows.map Grid.ofRows
private theorem box29715_10_gram9_run0_eq : (box29715_10_gram8_left.bind (run row29715Orientation.signs 1 0x3210)) = box29715_10_gram9_run0 := by decide +kernel

private theorem box29715_10_gram9_run : box29715_10_gram8_left.bind (run row29715Orientation.signs 1 0x3210) = box29715_10_gram9_run0 :=
  box29715_10_gram9_run0_eq

private def box29715_10_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_10_gram9_run0 0 0 2 4 (-123511881175484) false).map Grid.toRows)
private def box29715_10_gram9_left : Option (Grid 12) := box29715_10_gram9_leftRows.map Grid.ofRows
private theorem box29715_10_gram9_left_eq : splitChild? row29715Orientation.signs box29715_10_gram9_run0 0 0 2 4 (-123511881175484) false = box29715_10_gram9_left := by decide +kernel

private def box29715_10_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_10_gram9_run0 0 0 2 4 (-123511881175484) true).map Grid.toRows)
private def box29715_10_gram9_right : Option (Grid 12) := box29715_10_gram9_rightRows.map Grid.ofRows
private theorem box29715_10_gram9_right_eq : splitChild? row29715Orientation.signs box29715_10_gram9_run0 0 0 2 4 (-123511881175484) true = box29715_10_gram9_right := by decide +kernel

private def box29715_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_10_gram9_left.bind (run row29715Orientation.signs 3 0x718287425241))).map Grid.toRows)
private def box29715_10_gram10_run0 : Option (Grid 12) := box29715_10_gram10_run0Rows.map Grid.ofRows
private theorem box29715_10_gram10_run0_eq : (box29715_10_gram9_left.bind (run row29715Orientation.signs 3 0x718287425241)) = box29715_10_gram10_run0 := by decide +kernel

private theorem box29715_10_gram10_run : box29715_10_gram9_left.bind (run row29715Orientation.signs 3 0x718287425241) = box29715_10_gram10_run0 :=
  box29715_10_gram10_run0_eq

private def box29715_10_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_10_gram10_run0 0 0 1 2 (39624960462572) false).map Grid.toRows)
private def box29715_10_gram10_left : Option (Grid 12) := box29715_10_gram10_leftRows.map Grid.ofRows
private theorem box29715_10_gram10_left_eq : splitChild? row29715Orientation.signs box29715_10_gram10_run0 0 0 1 2 (39624960462572) false = box29715_10_gram10_left := by decide +kernel

private def box29715_10_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_10_gram10_run0 0 0 1 2 (39624960462572) true).map Grid.toRows)
private def box29715_10_gram10_right : Option (Grid 12) := box29715_10_gram10_rightRows.map Grid.ofRows
private theorem box29715_10_gram10_right_eq : splitChild? row29715Orientation.signs box29715_10_gram10_run0 0 0 1 2 (39624960462572) true = box29715_10_gram10_right := by decide +kernel

private def box29715_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_10_gram10_left.bind (run row29715Orientation.signs 32 0x328132ba83b9a275b365b26575846392b821852163215321634032ba52b6a275b365b2657584a2536192b291928140518521b3216321532150216340631052b6b265b1658174619271829132b29192814321602152b6b1658174619271829132b291438192818321b26581747142524161203210))).map Grid.toRows)
private def box29715_10_gram11_run0 : Option (Grid 12) := box29715_10_gram11_run0Rows.map Grid.ofRows
private theorem box29715_10_gram11_run0_eq : (box29715_10_gram10_left.bind (run row29715Orientation.signs 32 0x328132ba83b9a275b365b26575846392b821852163215321634032ba52b6a275b365b2657584a2536192b291928140518521b3216321532150216340631052b6b265b1658174619271829132b29192814321602152b6b1658174619271829132b291438192818321b26581747142524161203210)) = box29715_10_gram11_run0 := by decide +kernel

private def box29715_10_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_10_gram11_run0.bind (run row29715Orientation.signs 26 0x328132ba83b9a275b365b26575846392b821852163215321634032ba52b6a275b365b2657584a2536192b291928140518521b321))).map Grid.toRows)
private def box29715_10_gram11_run32 : Option (Grid 12) := box29715_10_gram11_run32Rows.map Grid.ofRows
private theorem box29715_10_gram11_run32_eq : (box29715_10_gram11_run0.bind (run row29715Orientation.signs 26 0x328132ba83b9a275b365b26575846392b821852163215321634032ba52b6a275b365b2657584a2536192b291928140518521b321)) = box29715_10_gram11_run32 := by decide +kernel

private theorem box29715_10_gram11_run : box29715_10_gram10_left.bind (run row29715Orientation.signs 58 0x328132ba83b9a275b365b26575846392b821852163215321634032ba52b6a275b365b2657584a2536192b291928140518521b3216321532150216340631052b6b265b1658174619271829132b29192814321602152b6b1658174619271829132b291438192818321b26581747142524161203210) = box29715_10_gram11_run32 :=
  run_from_eq row29715Orientation.signs 32 26 0x328132ba83b9a275b365b26575846392b821852163215321634032ba52b6a275b365b2657584a2536192b291928140518521b3216321532150216340631052b6b265b1658174619271829132b29192814321602152b6b1658174619271829132b291438192818321b26581747142524161203210 box29715_10_gram11_run0_eq (box29715_10_gram11_run32_eq)

def box29715_10_gram11 : Tree 12 := .close 58 0x328132ba83b9a275b365b26575846392b821852163215321634032ba52b6a275b365b2657584a2536192b291928140518521b3216321532150216340631052b6b265b1658174619271829132b29192814321602152b6b1658174619271829132b291438192818321b26581747142524161203210
private theorem box29715_10_gram11_checked : box29715_10_gram11.checkToFrom row29715Orientation.signs (fun _ => false) box29715_10_gram10_left = true :=
  Tree.checkToFrom_close_eq box29715_10_gram11_run (by decide +kernel)

private def box29715_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_10_gram10_right.bind (run row29715Orientation.signs 23 0x90629652605260429532903292815271754152415321321081742174715475a37382718271428321532150213210))).map Grid.toRows)
private def box29715_10_gram12_run0 : Option (Grid 12) := box29715_10_gram12_run0Rows.map Grid.ofRows
private theorem box29715_10_gram12_run0_eq : (box29715_10_gram10_right.bind (run row29715Orientation.signs 23 0x90629652605260429532903292815271754152415321321081742174715475a37382718271428321532150213210)) = box29715_10_gram12_run0 := by decide +kernel

private theorem box29715_10_gram12_run : box29715_10_gram10_right.bind (run row29715Orientation.signs 23 0x90629652605260429532903292815271754152415321321081742174715475a37382718271428321532150213210) = box29715_10_gram12_run0 :=
  box29715_10_gram12_run0_eq

def box29715_10_gram12 : Tree 12 := .close 23 0x90629652605260429532903292815271754152415321321081742174715475a37382718271428321532150213210
private theorem box29715_10_gram12_checked : box29715_10_gram12.checkToFrom row29715Orientation.signs (fun _ => false) box29715_10_gram10_right = true :=
  Tree.checkToFrom_close_eq box29715_10_gram12_run (by decide +kernel)

def box29715_10_gram10 : Tree 12 := .split 3 0x718287425241 1 2 (39624960462572) box29715_10_gram11 box29715_10_gram12
private theorem box29715_10_gram10_checked : box29715_10_gram10.checkToFrom row29715Orientation.signs (fun _ => false) box29715_10_gram9_left = true :=
  Tree.checkToFrom_split_eq box29715_10_gram10_run box29715_10_gram10_left_eq box29715_10_gram10_right_eq box29715_10_gram11_checked box29715_10_gram12_checked

private def box29715_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_10_gram9_right.bind (run row29715Orientation.signs 32 0x725475a3a5b27352b281425152415321321052b632a5a275b26575842154a2538572b152b891b281532152b6b265b16575848174619271826152b891b2819281b821852152b6b265b1658174619271826152b891b2819281b82152b6b26581747182b891b291928152b681747182b2919281b26581747182874281425241))).map Grid.toRows)
private def box29715_10_gram13_run0 : Option (Grid 12) := box29715_10_gram13_run0Rows.map Grid.ofRows
private theorem box29715_10_gram13_run0_eq : (box29715_10_gram9_right.bind (run row29715Orientation.signs 32 0x725475a3a5b27352b281425152415321321052b632a5a275b26575842154a2538572b152b891b281532152b6b265b16575848174619271826152b891b2819281b821852152b6b265b1658174619271826152b891b2819281b82152b6b26581747182b891b291928152b681747182b2919281b26581747182874281425241)) = box29715_10_gram13_run0 := by decide +kernel

private def box29715_10_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_10_gram13_run0.bind (run row29715Orientation.signs 31 0x725475a3a5b27352b281425152415321321052b632a5a275b26575842154a2538572b152b891b281532152b6b265b16575848174619271826152b891b281))).map Grid.toRows)
private def box29715_10_gram13_run32 : Option (Grid 12) := box29715_10_gram13_run32Rows.map Grid.ofRows
private theorem box29715_10_gram13_run32_eq : (box29715_10_gram13_run0.bind (run row29715Orientation.signs 31 0x725475a3a5b27352b281425152415321321052b632a5a275b26575842154a2538572b152b891b281532152b6b265b16575848174619271826152b891b281)) = box29715_10_gram13_run32 := by decide +kernel

private theorem box29715_10_gram13_run : box29715_10_gram9_right.bind (run row29715Orientation.signs 63 0x725475a3a5b27352b281425152415321321052b632a5a275b26575842154a2538572b152b891b281532152b6b265b16575848174619271826152b891b2819281b821852152b6b265b1658174619271826152b891b2819281b82152b6b26581747182b891b291928152b681747182b2919281b26581747182874281425241) = box29715_10_gram13_run32 :=
  run_from_eq row29715Orientation.signs 32 31 0x725475a3a5b27352b281425152415321321052b632a5a275b26575842154a2538572b152b891b281532152b6b265b16575848174619271826152b891b2819281b821852152b6b265b1658174619271826152b891b2819281b82152b6b26581747182b891b291928152b681747182b2919281b26581747182874281425241 box29715_10_gram13_run0_eq (box29715_10_gram13_run32_eq)

def box29715_10_gram13 : Tree 12 := .close 63 0x725475a3a5b27352b281425152415321321052b632a5a275b26575842154a2538572b152b891b281532152b6b265b16575848174619271826152b891b2819281b821852152b6b265b1658174619271826152b891b2819281b82152b6b26581747182b891b291928152b681747182b2919281b26581747182874281425241
private theorem box29715_10_gram13_checked : box29715_10_gram13.checkToFrom row29715Orientation.signs (fun _ => false) box29715_10_gram9_right = true :=
  Tree.checkToFrom_close_eq box29715_10_gram13_run (by decide +kernel)

def box29715_10_gram9 : Tree 12 := .split 1 0x3210 2 4 (-123511881175484) box29715_10_gram10 box29715_10_gram13
private theorem box29715_10_gram9_checked : box29715_10_gram9.checkToFrom row29715Orientation.signs (fun _ => false) box29715_10_gram8_left = true :=
  Tree.checkToFrom_split_eq box29715_10_gram9_run box29715_10_gram9_left_eq box29715_10_gram9_right_eq box29715_10_gram10_checked box29715_10_gram13_checked

private def box29715_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_10_gram8_right.bind (run row29715Orientation.signs 24 0x2174715475a37543738243728742427373824382837287428732427343828372713273a5532173825241832143213210))).map Grid.toRows)
private def box29715_10_gram14_run0 : Option (Grid 12) := box29715_10_gram14_run0Rows.map Grid.ofRows
private theorem box29715_10_gram14_run0_eq : (box29715_10_gram8_right.bind (run row29715Orientation.signs 24 0x2174715475a37543738243728742427373824382837287428732427343828372713273a5532173825241832143213210)) = box29715_10_gram14_run0 := by decide +kernel

private theorem box29715_10_gram14_run : box29715_10_gram8_right.bind (run row29715Orientation.signs 24 0x2174715475a37543738243728742427373824382837287428732427343828372713273a5532173825241832143213210) = box29715_10_gram14_run0 :=
  box29715_10_gram14_run0_eq

def box29715_10_gram14 : Tree 12 := .close 24 0x2174715475a37543738243728742427373824382837287428732427343828372713273a5532173825241832143213210
private theorem box29715_10_gram14_checked : box29715_10_gram14.checkToFrom row29715Orientation.signs (fun _ => false) box29715_10_gram8_right = true :=
  Tree.checkToFrom_close_eq box29715_10_gram14_run (by decide +kernel)

def box29715_10_gram8 : Tree 12 := .split 1 0x8742 1 2 (53753950520046) box29715_10_gram9 box29715_10_gram14
private theorem box29715_10_gram8_checked : box29715_10_gram8.checkToFrom row29715Orientation.signs (fun _ => false) box29715_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box29715_10_gram8_run box29715_10_gram8_left_eq box29715_10_gram8_right_eq box29715_10_gram9_checked box29715_10_gram14_checked

def box29715_10_gram2 : Tree 12 := .split 1 0x4251 2 4 (-138512595240339) box29715_10_gram3 box29715_10_gram8
private theorem box29715_10_gram2_checked : box29715_10_gram2.checkToFrom row29715Orientation.signs (fun _ => false) box29715_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box29715_10_gram2_run box29715_10_gram2_left_eq box29715_10_gram2_right_eq box29715_10_gram3_checked box29715_10_gram8_checked

private def box29715_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_10_gram1_right.bind (run row29715Orientation.signs 16 0x312032a773a5a2757584a2537382874285324251534152418321432121303210))).map Grid.toRows)
private def box29715_10_gram15_run0 : Option (Grid 12) := box29715_10_gram15_run0Rows.map Grid.ofRows
private theorem box29715_10_gram15_run0_eq : (box29715_10_gram1_right.bind (run row29715Orientation.signs 16 0x312032a773a5a2757584a2537382874285324251534152418321432121303210)) = box29715_10_gram15_run0 := by decide +kernel

private theorem box29715_10_gram15_run : box29715_10_gram1_right.bind (run row29715Orientation.signs 16 0x312032a773a5a2757584a2537382874285324251534152418321432121303210) = box29715_10_gram15_run0 :=
  box29715_10_gram15_run0_eq

def box29715_10_gram15 : Tree 12 := .close 16 0x312032a773a5a2757584a2537382874285324251534152418321432121303210
private theorem box29715_10_gram15_checked : box29715_10_gram15.checkToFrom row29715Orientation.signs (fun _ => false) box29715_10_gram1_right = true :=
  Tree.checkToFrom_close_eq box29715_10_gram15_run (by decide +kernel)

def box29715_10_gram1 : Tree 12 := .split 1 0x2140 1 2 (82011930634994) box29715_10_gram2 box29715_10_gram15
private theorem box29715_10_gram1_checked : box29715_10_gram1.checkToFrom row29715Orientation.signs (fun _ => false) box29715_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box29715_10_gram1_run box29715_10_gram1_left_eq box29715_10_gram1_right_eq box29715_10_gram2_checked box29715_10_gram15_checked

private def box29715_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_10_gram0_right.bind (run row29715Orientation.signs 1 0x8742))).map Grid.toRows)
private def box29715_10_gram16_run0 : Option (Grid 12) := box29715_10_gram16_run0Rows.map Grid.ofRows
private theorem box29715_10_gram16_run0_eq : (box29715_10_gram0_right.bind (run row29715Orientation.signs 1 0x8742)) = box29715_10_gram16_run0 := by decide +kernel

private theorem box29715_10_gram16_run : box29715_10_gram0_right.bind (run row29715Orientation.signs 1 0x8742) = box29715_10_gram16_run0 :=
  box29715_10_gram16_run0_eq

private def box29715_10_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_10_gram16_run0 0 0 1 2 (89969324970444) false).map Grid.toRows)
private def box29715_10_gram16_left : Option (Grid 12) := box29715_10_gram16_leftRows.map Grid.ofRows
private theorem box29715_10_gram16_left_eq : splitChild? row29715Orientation.signs box29715_10_gram16_run0 0 0 1 2 (89969324970444) false = box29715_10_gram16_left := by decide +kernel

private def box29715_10_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_10_gram16_run0 0 0 1 2 (89969324970444) true).map Grid.toRows)
private def box29715_10_gram16_right : Option (Grid 12) := box29715_10_gram16_rightRows.map Grid.ofRows
private theorem box29715_10_gram16_right_eq : splitChild? row29715Orientation.signs box29715_10_gram16_run0 0 0 1 2 (89969324970444) true = box29715_10_gram16_right := by decide +kernel

private theorem box29715_10_gram17_run : box29715_10_gram16_left.bind (run row29715Orientation.signs 0 0x0) = box29715_10_gram16_left :=
  run_from_zero row29715Orientation.signs 0 box29715_10_gram16_left

private def box29715_10_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_10_gram16_left 0 0 2 4 (-67003568757863) false).map Grid.toRows)
private def box29715_10_gram17_left : Option (Grid 12) := box29715_10_gram17_leftRows.map Grid.ofRows
private theorem box29715_10_gram17_left_eq : splitChild? row29715Orientation.signs box29715_10_gram16_left 0 0 2 4 (-67003568757863) false = box29715_10_gram17_left := by decide +kernel

private def box29715_10_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_10_gram16_left 0 0 2 4 (-67003568757863) true).map Grid.toRows)
private def box29715_10_gram17_right : Option (Grid 12) := box29715_10_gram17_rightRows.map Grid.ofRows
private theorem box29715_10_gram17_right_eq : splitChild? row29715Orientation.signs box29715_10_gram16_left 0 0 2 4 (-67003568757863) true = box29715_10_gram17_right := by decide +kernel

private def box29715_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_10_gram17_left.bind (run row29715Orientation.signs 1 0x8742))).map Grid.toRows)
private def box29715_10_gram18_run0 : Option (Grid 12) := box29715_10_gram18_run0Rows.map Grid.ofRows
private theorem box29715_10_gram18_run0_eq : (box29715_10_gram17_left.bind (run row29715Orientation.signs 1 0x8742)) = box29715_10_gram18_run0 := by decide +kernel

private theorem box29715_10_gram18_run : box29715_10_gram17_left.bind (run row29715Orientation.signs 1 0x8742) = box29715_10_gram18_run0 :=
  box29715_10_gram18_run0_eq

private def box29715_10_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_10_gram18_run0 0 0 1 2 (57732647687771) false).map Grid.toRows)
private def box29715_10_gram18_left : Option (Grid 12) := box29715_10_gram18_leftRows.map Grid.ofRows
private theorem box29715_10_gram18_left_eq : splitChild? row29715Orientation.signs box29715_10_gram18_run0 0 0 1 2 (57732647687771) false = box29715_10_gram18_left := by decide +kernel

private def box29715_10_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_10_gram18_run0 0 0 1 2 (57732647687771) true).map Grid.toRows)
private def box29715_10_gram18_right : Option (Grid 12) := box29715_10_gram18_rightRows.map Grid.ofRows
private theorem box29715_10_gram18_right_eq : splitChild? row29715Orientation.signs box29715_10_gram18_run0 0 0 1 2 (57732647687771) true = box29715_10_gram18_right := by decide +kernel

private def box29715_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_10_gram18_left.bind (run row29715Orientation.signs 12 0x52b6b26552b6b26552b6b26552b6b2657182928152413210))).map Grid.toRows)
private def box29715_10_gram19_run0 : Option (Grid 12) := box29715_10_gram19_run0Rows.map Grid.ofRows
private theorem box29715_10_gram19_run0_eq : (box29715_10_gram18_left.bind (run row29715Orientation.signs 12 0x52b6b26552b6b26552b6b26552b6b2657182928152413210)) = box29715_10_gram19_run0 := by decide +kernel

private theorem box29715_10_gram19_run : box29715_10_gram18_left.bind (run row29715Orientation.signs 12 0x52b6b26552b6b26552b6b26552b6b2657182928152413210) = box29715_10_gram19_run0 :=
  box29715_10_gram19_run0_eq

private def box29715_10_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_10_gram19_run0 0 0 2 4 (-87757367934246) false).map Grid.toRows)
private def box29715_10_gram19_left : Option (Grid 12) := box29715_10_gram19_leftRows.map Grid.ofRows
private theorem box29715_10_gram19_left_eq : splitChild? row29715Orientation.signs box29715_10_gram19_run0 0 0 2 4 (-87757367934246) false = box29715_10_gram19_left := by decide +kernel

private def box29715_10_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_10_gram19_run0 0 0 2 4 (-87757367934246) true).map Grid.toRows)
private def box29715_10_gram19_right : Option (Grid 12) := box29715_10_gram19_rightRows.map Grid.ofRows
private theorem box29715_10_gram19_right_eq : splitChild? row29715Orientation.signs box29715_10_gram19_run0 0 0 2 4 (-87757367934246) true = box29715_10_gram19_right := by decide +kernel

private def box29715_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_10_gram19_left.bind (run row29715Orientation.signs 3 0x817487427142))).map Grid.toRows)
private def box29715_10_gram20_run0 : Option (Grid 12) := box29715_10_gram20_run0Rows.map Grid.ofRows
private theorem box29715_10_gram20_run0_eq : (box29715_10_gram19_left.bind (run row29715Orientation.signs 3 0x817487427142)) = box29715_10_gram20_run0 := by decide +kernel

private theorem box29715_10_gram20_run : box29715_10_gram19_left.bind (run row29715Orientation.signs 3 0x817487427142) = box29715_10_gram20_run0 :=
  box29715_10_gram20_run0_eq

private def box29715_10_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_10_gram20_run0 0 0 1 2 (41614309046434) false).map Grid.toRows)
private def box29715_10_gram20_left : Option (Grid 12) := box29715_10_gram20_leftRows.map Grid.ofRows
private theorem box29715_10_gram20_left_eq : splitChild? row29715Orientation.signs box29715_10_gram20_run0 0 0 1 2 (41614309046434) false = box29715_10_gram20_left := by decide +kernel

private def box29715_10_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_10_gram20_run0 0 0 1 2 (41614309046434) true).map Grid.toRows)
private def box29715_10_gram20_right : Option (Grid 12) := box29715_10_gram20_rightRows.map Grid.ofRows
private theorem box29715_10_gram20_right_eq : splitChild? row29715Orientation.signs box29715_10_gram20_run0 0 0 1 2 (41614309046434) true = box29715_10_gram20_right := by decide +kernel

private def box29715_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_10_gram20_left.bind (run row29715Orientation.signs 6 0x514252b6b265b29192815241))).map Grid.toRows)
private def box29715_10_gram21_run0 : Option (Grid 12) := box29715_10_gram21_run0Rows.map Grid.ofRows
private theorem box29715_10_gram21_run0_eq : (box29715_10_gram20_left.bind (run row29715Orientation.signs 6 0x514252b6b265b29192815241)) = box29715_10_gram21_run0 := by decide +kernel

private theorem box29715_10_gram21_run : box29715_10_gram20_left.bind (run row29715Orientation.signs 6 0x514252b6b265b29192815241) = box29715_10_gram21_run0 :=
  box29715_10_gram21_run0_eq

def box29715_10_gram21 : Tree 12 := .close 6 0x514252b6b265b29192815241
private theorem box29715_10_gram21_checked : box29715_10_gram21.checkToFrom row29715Orientation.signs (fun _ => false) box29715_10_gram20_left = true :=
  Tree.checkToFrom_close_eq box29715_10_gram21_run (by decide +kernel)

private def box29715_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_10_gram20_right.bind (run row29715Orientation.signs 16 0xb1626152b29152b6b1656192913292b1b2919281b26581746152714252413210))).map Grid.toRows)
private def box29715_10_gram22_run0 : Option (Grid 12) := box29715_10_gram22_run0Rows.map Grid.ofRows
private theorem box29715_10_gram22_run0_eq : (box29715_10_gram20_right.bind (run row29715Orientation.signs 16 0xb1626152b29152b6b1656192913292b1b2919281b26581746152714252413210)) = box29715_10_gram22_run0 := by decide +kernel

private theorem box29715_10_gram22_run : box29715_10_gram20_right.bind (run row29715Orientation.signs 16 0xb1626152b29152b6b1656192913292b1b2919281b26581746152714252413210) = box29715_10_gram22_run0 :=
  box29715_10_gram22_run0_eq

def box29715_10_gram22 : Tree 12 := .close 16 0xb1626152b29152b6b1656192913292b1b2919281b26581746152714252413210
private theorem box29715_10_gram22_checked : box29715_10_gram22.checkToFrom row29715Orientation.signs (fun _ => false) box29715_10_gram20_right = true :=
  Tree.checkToFrom_close_eq box29715_10_gram22_run (by decide +kernel)

def box29715_10_gram20 : Tree 12 := .split 3 0x817487427142 1 2 (41614309046434) box29715_10_gram21 box29715_10_gram22
private theorem box29715_10_gram20_checked : box29715_10_gram20.checkToFrom row29715Orientation.signs (fun _ => false) box29715_10_gram19_left = true :=
  Tree.checkToFrom_split_eq box29715_10_gram20_run box29715_10_gram20_left_eq box29715_10_gram20_right_eq box29715_10_gram21_checked box29715_10_gram22_checked

private def box29715_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_10_gram19_right.bind (run row29715Orientation.signs 32 0x8321321083b932b921b9b18661b5b265b165817471b2b192619286727642614292b1b8919281b821b321324052b664b5b265817471b2b472b421432152b6b2657684615287427142439152419421))).map Grid.toRows)
private def box29715_10_gram23_run0 : Option (Grid 12) := box29715_10_gram23_run0Rows.map Grid.ofRows
private theorem box29715_10_gram23_run0_eq : (box29715_10_gram19_right.bind (run row29715Orientation.signs 32 0x8321321083b932b921b9b18661b5b265b165817471b2b192619286727642614292b1b8919281b821b321324052b664b5b265817471b2b472b421432152b6b2657684615287427142439152419421)) = box29715_10_gram23_run0 := by decide +kernel

private def box29715_10_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_10_gram23_run0.bind (run row29715Orientation.signs 7 0x8321321083b932b921b9b18661b5))).map Grid.toRows)
private def box29715_10_gram23_run32 : Option (Grid 12) := box29715_10_gram23_run32Rows.map Grid.ofRows
private theorem box29715_10_gram23_run32_eq : (box29715_10_gram23_run0.bind (run row29715Orientation.signs 7 0x8321321083b932b921b9b18661b5)) = box29715_10_gram23_run32 := by decide +kernel

private theorem box29715_10_gram23_run : box29715_10_gram19_right.bind (run row29715Orientation.signs 39 0x8321321083b932b921b9b18661b5b265b165817471b2b192619286727642614292b1b8919281b821b321324052b664b5b265817471b2b472b421432152b6b2657684615287427142439152419421) = box29715_10_gram23_run32 :=
  run_from_eq row29715Orientation.signs 32 7 0x8321321083b932b921b9b18661b5b265b165817471b2b192619286727642614292b1b8919281b821b321324052b664b5b265817471b2b472b421432152b6b2657684615287427142439152419421 box29715_10_gram23_run0_eq (box29715_10_gram23_run32_eq)

def box29715_10_gram23 : Tree 12 := .close 39 0x8321321083b932b921b9b18661b5b265b165817471b2b192619286727642614292b1b8919281b821b321324052b664b5b265817471b2b472b421432152b6b2657684615287427142439152419421
private theorem box29715_10_gram23_checked : box29715_10_gram23.checkToFrom row29715Orientation.signs (fun _ => false) box29715_10_gram19_right = true :=
  Tree.checkToFrom_close_eq box29715_10_gram23_run (by decide +kernel)

def box29715_10_gram19 : Tree 12 := .split 12 0x52b6b26552b6b26552b6b26552b6b2657182928152413210 2 4 (-87757367934246) box29715_10_gram20 box29715_10_gram23
private theorem box29715_10_gram19_checked : box29715_10_gram19.checkToFrom row29715Orientation.signs (fun _ => false) box29715_10_gram18_left = true :=
  Tree.checkToFrom_split_eq box29715_10_gram19_run box29715_10_gram19_left_eq box29715_10_gram19_right_eq box29715_10_gram20_checked box29715_10_gram23_checked

private def box29715_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_10_gram18_right.bind (run row29715Orientation.signs 2 0x80323210))).map Grid.toRows)
private def box29715_10_gram24_run0 : Option (Grid 12) := box29715_10_gram24_run0Rows.map Grid.ofRows
private theorem box29715_10_gram24_run0_eq : (box29715_10_gram18_right.bind (run row29715Orientation.signs 2 0x80323210)) = box29715_10_gram24_run0 := by decide +kernel

private theorem box29715_10_gram24_run : box29715_10_gram18_right.bind (run row29715Orientation.signs 2 0x80323210) = box29715_10_gram24_run0 :=
  box29715_10_gram24_run0_eq

private def box29715_10_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_10_gram24_run0 0 0 2 4 (-87757367934246) false).map Grid.toRows)
private def box29715_10_gram24_left : Option (Grid 12) := box29715_10_gram24_leftRows.map Grid.ofRows
private theorem box29715_10_gram24_left_eq : splitChild? row29715Orientation.signs box29715_10_gram24_run0 0 0 2 4 (-87757367934246) false = box29715_10_gram24_left := by decide +kernel

private def box29715_10_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_10_gram24_run0 0 0 2 4 (-87757367934246) true).map Grid.toRows)
private def box29715_10_gram24_right : Option (Grid 12) := box29715_10_gram24_rightRows.map Grid.ofRows
private theorem box29715_10_gram24_right_eq : splitChild? row29715Orientation.signs box29715_10_gram24_run0 0 0 2 4 (-87757367934246) true = box29715_10_gram24_right := by decide +kernel

private def box29715_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_10_gram24_left.bind (run row29715Orientation.signs 6 0x73a553214382874280425241))).map Grid.toRows)
private def box29715_10_gram25_run0 : Option (Grid 12) := box29715_10_gram25_run0Rows.map Grid.ofRows
private theorem box29715_10_gram25_run0_eq : (box29715_10_gram24_left.bind (run row29715Orientation.signs 6 0x73a553214382874280425241)) = box29715_10_gram25_run0 := by decide +kernel

private theorem box29715_10_gram25_run : box29715_10_gram24_left.bind (run row29715Orientation.signs 6 0x73a553214382874280425241) = box29715_10_gram25_run0 :=
  box29715_10_gram25_run0_eq

private def box29715_10_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_10_gram25_run0 0 0 1 2 (73850986329107) false).map Grid.toRows)
private def box29715_10_gram25_left : Option (Grid 12) := box29715_10_gram25_leftRows.map Grid.ofRows
private theorem box29715_10_gram25_left_eq : splitChild? row29715Orientation.signs box29715_10_gram25_run0 0 0 1 2 (73850986329107) false = box29715_10_gram25_left := by decide +kernel

private def box29715_10_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_10_gram25_run0 0 0 1 2 (73850986329107) true).map Grid.toRows)
private def box29715_10_gram25_right : Option (Grid 12) := box29715_10_gram25_rightRows.map Grid.ofRows
private theorem box29715_10_gram25_right_eq : splitChild? row29715Orientation.signs box29715_10_gram25_run0 0 0 1 2 (73850986329107) true = box29715_10_gram25_right := by decide +kernel

private def box29715_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_10_gram25_left.bind (run row29715Orientation.signs 32 0xa274a4734273a453a2437382437287424321a47042a773a5a274a453a253a54375435243a0437382437283215321a47073a5a4537082804252415321432140213210))).map Grid.toRows)
private def box29715_10_gram26_run0 : Option (Grid 12) := box29715_10_gram26_run0Rows.map Grid.ofRows
private theorem box29715_10_gram26_run0_eq : (box29715_10_gram25_left.bind (run row29715Orientation.signs 32 0xa274a4734273a453a2437382437287424321a47042a773a5a274a453a253a54375435243a0437382437283215321a47073a5a4537082804252415321432140213210)) = box29715_10_gram26_run0 := by decide +kernel

private def box29715_10_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_10_gram26_run0.bind (run row29715Orientation.signs 1 0xa274))).map Grid.toRows)
private def box29715_10_gram26_run32 : Option (Grid 12) := box29715_10_gram26_run32Rows.map Grid.ofRows
private theorem box29715_10_gram26_run32_eq : (box29715_10_gram26_run0.bind (run row29715Orientation.signs 1 0xa274)) = box29715_10_gram26_run32 := by decide +kernel

private theorem box29715_10_gram26_run : box29715_10_gram25_left.bind (run row29715Orientation.signs 33 0xa274a4734273a453a2437382437287424321a47042a773a5a274a453a253a54375435243a0437382437283215321a47073a5a4537082804252415321432140213210) = box29715_10_gram26_run32 :=
  run_from_eq row29715Orientation.signs 32 1 0xa274a4734273a453a2437382437287424321a47042a773a5a274a453a253a54375435243a0437382437283215321a47073a5a4537082804252415321432140213210 box29715_10_gram26_run0_eq (box29715_10_gram26_run32_eq)

def box29715_10_gram26 : Tree 12 := .close 33 0xa274a4734273a453a2437382437287424321a47042a773a5a274a453a253a54375435243a0437382437283215321a47073a5a4537082804252415321432140213210
private theorem box29715_10_gram26_checked : box29715_10_gram26.checkToFrom row29715Orientation.signs (fun _ => false) box29715_10_gram25_left = true :=
  Tree.checkToFrom_close_eq box29715_10_gram26_run (by decide +kernel)

private def box29715_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_10_gram25_right.bind (run row29715Orientation.signs 15 0x705475a37543504373827082437273428032403183215321432150213210))).map Grid.toRows)
private def box29715_10_gram27_run0 : Option (Grid 12) := box29715_10_gram27_run0Rows.map Grid.ofRows
private theorem box29715_10_gram27_run0_eq : (box29715_10_gram25_right.bind (run row29715Orientation.signs 15 0x705475a37543504373827082437273428032403183215321432150213210)) = box29715_10_gram27_run0 := by decide +kernel

private theorem box29715_10_gram27_run : box29715_10_gram25_right.bind (run row29715Orientation.signs 15 0x705475a37543504373827082437273428032403183215321432150213210) = box29715_10_gram27_run0 :=
  box29715_10_gram27_run0_eq

def box29715_10_gram27 : Tree 12 := .close 15 0x705475a37543504373827082437273428032403183215321432150213210
private theorem box29715_10_gram27_checked : box29715_10_gram27.checkToFrom row29715Orientation.signs (fun _ => false) box29715_10_gram25_right = true :=
  Tree.checkToFrom_close_eq box29715_10_gram27_run (by decide +kernel)

def box29715_10_gram25 : Tree 12 := .split 6 0x73a553214382874280425241 1 2 (73850986329107) box29715_10_gram26 box29715_10_gram27
private theorem box29715_10_gram25_checked : box29715_10_gram25.checkToFrom row29715Orientation.signs (fun _ => false) box29715_10_gram24_left = true :=
  Tree.checkToFrom_split_eq box29715_10_gram25_run box29715_10_gram25_left_eq box29715_10_gram25_right_eq box29715_10_gram26_checked box29715_10_gram27_checked

private def box29715_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_10_gram24_right.bind (run row29715Orientation.signs 18 0x63ba52b673a5b265b321532152b6b265a64052b6b265a47052b6b2657082804260425241))).map Grid.toRows)
private def box29715_10_gram28_run0 : Option (Grid 12) := box29715_10_gram28_run0Rows.map Grid.ofRows
private theorem box29715_10_gram28_run0_eq : (box29715_10_gram24_right.bind (run row29715Orientation.signs 18 0x63ba52b673a5b265b321532152b6b265a64052b6b265a47052b6b2657082804260425241)) = box29715_10_gram28_run0 := by decide +kernel

private theorem box29715_10_gram28_run : box29715_10_gram24_right.bind (run row29715Orientation.signs 18 0x63ba52b673a5b265b321532152b6b265a64052b6b265a47052b6b2657082804260425241) = box29715_10_gram28_run0 :=
  box29715_10_gram28_run0_eq

private def box29715_10_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_10_gram28_run0 0 0 1 2 (73850986329107) false).map Grid.toRows)
private def box29715_10_gram28_left : Option (Grid 12) := box29715_10_gram28_leftRows.map Grid.ofRows
private theorem box29715_10_gram28_left_eq : splitChild? row29715Orientation.signs box29715_10_gram28_run0 0 0 1 2 (73850986329107) false = box29715_10_gram28_left := by decide +kernel

private def box29715_10_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29715Orientation.signs box29715_10_gram28_run0 0 0 1 2 (73850986329107) true).map Grid.toRows)
private def box29715_10_gram28_right : Option (Grid 12) := box29715_10_gram28_rightRows.map Grid.ofRows
private theorem box29715_10_gram28_right_eq : splitChild? row29715Orientation.signs box29715_10_gram28_run0 0 0 1 2 (73850986329107) true = box29715_10_gram28_right := by decide +kernel

private def box29715_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_10_gram28_left.bind (run row29715Orientation.signs 21 0x21b9b265b1655263615261329281532163ba52b6b265a653a6436352634281425241b321532143213210))).map Grid.toRows)
private def box29715_10_gram29_run0 : Option (Grid 12) := box29715_10_gram29_run0Rows.map Grid.ofRows
private theorem box29715_10_gram29_run0_eq : (box29715_10_gram28_left.bind (run row29715Orientation.signs 21 0x21b9b265b1655263615261329281532163ba52b6b265a653a6436352634281425241b321532143213210)) = box29715_10_gram29_run0 := by decide +kernel

private theorem box29715_10_gram29_run : box29715_10_gram28_left.bind (run row29715Orientation.signs 21 0x21b9b265b1655263615261329281532163ba52b6b265a653a6436352634281425241b321532143213210) = box29715_10_gram29_run0 :=
  box29715_10_gram29_run0_eq

def box29715_10_gram29 : Tree 12 := .close 21 0x21b9b265b1655263615261329281532163ba52b6b265a653a6436352634281425241b321532143213210
private theorem box29715_10_gram29_checked : box29715_10_gram29.checkToFrom row29715Orientation.signs (fun _ => false) box29715_10_gram28_left = true :=
  Tree.checkToFrom_close_eq box29715_10_gram29_run (by decide +kernel)

private def box29715_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_10_gram28_right.bind (run row29715Orientation.signs 13 0x50315321502152b6b265537475a3738252418321532143213210))).map Grid.toRows)
private def box29715_10_gram30_run0 : Option (Grid 12) := box29715_10_gram30_run0Rows.map Grid.ofRows
private theorem box29715_10_gram30_run0_eq : (box29715_10_gram28_right.bind (run row29715Orientation.signs 13 0x50315321502152b6b265537475a3738252418321532143213210)) = box29715_10_gram30_run0 := by decide +kernel

private theorem box29715_10_gram30_run : box29715_10_gram28_right.bind (run row29715Orientation.signs 13 0x50315321502152b6b265537475a3738252418321532143213210) = box29715_10_gram30_run0 :=
  box29715_10_gram30_run0_eq

def box29715_10_gram30 : Tree 12 := .close 13 0x50315321502152b6b265537475a3738252418321532143213210
private theorem box29715_10_gram30_checked : box29715_10_gram30.checkToFrom row29715Orientation.signs (fun _ => false) box29715_10_gram28_right = true :=
  Tree.checkToFrom_close_eq box29715_10_gram30_run (by decide +kernel)

def box29715_10_gram28 : Tree 12 := .split 18 0x63ba52b673a5b265b321532152b6b265a64052b6b265a47052b6b2657082804260425241 1 2 (73850986329107) box29715_10_gram29 box29715_10_gram30
private theorem box29715_10_gram28_checked : box29715_10_gram28.checkToFrom row29715Orientation.signs (fun _ => false) box29715_10_gram24_right = true :=
  Tree.checkToFrom_split_eq box29715_10_gram28_run box29715_10_gram28_left_eq box29715_10_gram28_right_eq box29715_10_gram29_checked box29715_10_gram30_checked

def box29715_10_gram24 : Tree 12 := .split 2 0x80323210 2 4 (-87757367934246) box29715_10_gram25 box29715_10_gram28
private theorem box29715_10_gram24_checked : box29715_10_gram24.checkToFrom row29715Orientation.signs (fun _ => false) box29715_10_gram18_right = true :=
  Tree.checkToFrom_split_eq box29715_10_gram24_run box29715_10_gram24_left_eq box29715_10_gram24_right_eq box29715_10_gram25_checked box29715_10_gram28_checked

def box29715_10_gram18 : Tree 12 := .split 1 0x8742 1 2 (57732647687771) box29715_10_gram19 box29715_10_gram24
private theorem box29715_10_gram18_checked : box29715_10_gram18.checkToFrom row29715Orientation.signs (fun _ => false) box29715_10_gram17_left = true :=
  Tree.checkToFrom_split_eq box29715_10_gram18_run box29715_10_gram18_left_eq box29715_10_gram18_right_eq box29715_10_gram19_checked box29715_10_gram24_checked

private def box29715_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_10_gram17_right.bind (run row29715Orientation.signs 3 0x874242878742))).map Grid.toRows)
private def box29715_10_gram31_run0 : Option (Grid 12) := box29715_10_gram31_run0Rows.map Grid.ofRows
private theorem box29715_10_gram31_run0_eq : (box29715_10_gram17_right.bind (run row29715Orientation.signs 3 0x874242878742)) = box29715_10_gram31_run0 := by decide +kernel

private theorem box29715_10_gram31_run : box29715_10_gram17_right.bind (run row29715Orientation.signs 3 0x874242878742) = box29715_10_gram31_run0 :=
  box29715_10_gram31_run0_eq

def box29715_10_gram31 : Tree 12 := .close 3 0x874242878742
private theorem box29715_10_gram31_checked : box29715_10_gram31.checkToFrom row29715Orientation.signs (fun _ => false) box29715_10_gram17_right = true :=
  Tree.checkToFrom_close_eq box29715_10_gram31_run (by decide +kernel)

def box29715_10_gram17 : Tree 12 := .split 0 0x0 2 4 (-67003568757863) box29715_10_gram18 box29715_10_gram31
private theorem box29715_10_gram17_checked : box29715_10_gram17.checkToFrom row29715Orientation.signs (fun _ => false) box29715_10_gram16_left = true :=
  Tree.checkToFrom_split_eq box29715_10_gram17_run box29715_10_gram17_left_eq box29715_10_gram17_right_eq box29715_10_gram18_checked box29715_10_gram31_checked

private def box29715_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29715_10_gram16_right.bind (run row29715Orientation.signs 28 0x5174715475a373827132832153212130321052b673a5b29373829281b321832153212130321052b6b2939132923121303210928121303210))).map Grid.toRows)
private def box29715_10_gram32_run0 : Option (Grid 12) := box29715_10_gram32_run0Rows.map Grid.ofRows
private theorem box29715_10_gram32_run0_eq : (box29715_10_gram16_right.bind (run row29715Orientation.signs 28 0x5174715475a373827132832153212130321052b673a5b29373829281b321832153212130321052b6b2939132923121303210928121303210)) = box29715_10_gram32_run0 := by decide +kernel

private theorem box29715_10_gram32_run : box29715_10_gram16_right.bind (run row29715Orientation.signs 28 0x5174715475a373827132832153212130321052b673a5b29373829281b321832153212130321052b6b2939132923121303210928121303210) = box29715_10_gram32_run0 :=
  box29715_10_gram32_run0_eq

def box29715_10_gram32 : Tree 12 := .close 28 0x5174715475a373827132832153212130321052b673a5b29373829281b321832153212130321052b6b2939132923121303210928121303210
private theorem box29715_10_gram32_checked : box29715_10_gram32.checkToFrom row29715Orientation.signs (fun _ => false) box29715_10_gram16_right = true :=
  Tree.checkToFrom_close_eq box29715_10_gram32_run (by decide +kernel)

def box29715_10_gram16 : Tree 12 := .split 1 0x8742 1 2 (89969324970444) box29715_10_gram17 box29715_10_gram32
private theorem box29715_10_gram16_checked : box29715_10_gram16.checkToFrom row29715Orientation.signs (fun _ => false) box29715_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box29715_10_gram16_run box29715_10_gram16_left_eq box29715_10_gram16_right_eq box29715_10_gram17_checked box29715_10_gram32_checked

def box29715_10_gram0 : Tree 12 := .split 2 0x43919486 2 4 (-108511167110628) box29715_10_gram1 box29715_10_gram16
private theorem box29715_10_gram0_checked : box29715_10_gram0.checkToFrom row29715Orientation.signs (fun _ => false) box29715_10_start = true :=
  Tree.checkToFrom_split_eq box29715_10_gram0_run box29715_10_gram0_left_eq box29715_10_gram0_right_eq box29715_10_gram1_checked box29715_10_gram16_checked

def box29715_10 : CoherenceTree 12 := .box box29715_10_gram0

theorem box29715_10_checked : box29715_10.withAngles row29715Pattern row29715Orientation.signs row29715Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29715Pattern) (s := row29715Orientation.signs) (cuts := row29715Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box29715_10_gram0)
    box29715_10_start_eq box29715_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
