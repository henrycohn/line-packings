module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part83.Row22604Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part83.Row22604Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22604 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22604_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22604Pattern row22604Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box22604_7_start : Option (Grid 12) := box22604_7_startRows.map Grid.ofRows
private theorem box22604_7_start_eq : (some (angleStart row22604Pattern row22604Cuts (206373934487043, 206743370393976))) = box22604_7_start := by decide +kernel

private def box22604_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_7_start.bind (run row22604Orientation.signs 10 0x215354713210a475715421537351853121303210))).map Grid.toRows)
private def box22604_7_gram0_run0 : Option (Grid 12) := box22604_7_gram0_run0Rows.map Grid.ofRows
private theorem box22604_7_gram0_run0_eq : (box22604_7_start.bind (run row22604Orientation.signs 10 0x215354713210a475715421537351853121303210)) = box22604_7_gram0_run0 := by decide +kernel

private theorem box22604_7_gram0_run : box22604_7_start.bind (run row22604Orientation.signs 10 0x215354713210a475715421537351853121303210) = box22604_7_gram0_run0 :=
  box22604_7_gram0_run0_eq

private def box22604_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_7_gram0_run0 0 0 2 3 (46091020491356) false).map Grid.toRows)
private def box22604_7_gram0_left : Option (Grid 12) := box22604_7_gram0_leftRows.map Grid.ofRows
private theorem box22604_7_gram0_left_eq : splitChild? row22604Orientation.signs box22604_7_gram0_run0 0 0 2 3 (46091020491356) false = box22604_7_gram0_left := by decide +kernel

private def box22604_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_7_gram0_run0 0 0 2 3 (46091020491356) true).map Grid.toRows)
private def box22604_7_gram0_right : Option (Grid 12) := box22604_7_gram0_rightRows.map Grid.ofRows
private theorem box22604_7_gram0_right_eq : splitChild? row22604Orientation.signs box22604_7_gram0_run0 0 0 2 3 (46091020491356) true = box22604_7_gram0_right := by decide +kernel

private def box22604_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_7_gram0_left.bind (run row22604Orientation.signs 2 0x50212130))).map Grid.toRows)
private def box22604_7_gram1_run0 : Option (Grid 12) := box22604_7_gram1_run0Rows.map Grid.ofRows
private theorem box22604_7_gram1_run0_eq : (box22604_7_gram0_left.bind (run row22604Orientation.signs 2 0x50212130)) = box22604_7_gram1_run0 := by decide +kernel

private theorem box22604_7_gram1_run : box22604_7_gram0_left.bind (run row22604Orientation.signs 2 0x50212130) = box22604_7_gram1_run0 :=
  box22604_7_gram1_run0_eq

private def box22604_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_7_gram1_run0 0 0 0 9 (44932964937274) false).map Grid.toRows)
private def box22604_7_gram1_left : Option (Grid 12) := box22604_7_gram1_leftRows.map Grid.ofRows
private theorem box22604_7_gram1_left_eq : splitChild? row22604Orientation.signs box22604_7_gram1_run0 0 0 0 9 (44932964937274) false = box22604_7_gram1_left := by decide +kernel

private def box22604_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_7_gram1_run0 0 0 0 9 (44932964937274) true).map Grid.toRows)
private def box22604_7_gram1_right : Option (Grid 12) := box22604_7_gram1_rightRows.map Grid.ofRows
private theorem box22604_7_gram1_right_eq : splitChild? row22604Orientation.signs box22604_7_gram1_run0 0 0 0 9 (44932964937274) true = box22604_7_gram1_right := by decide +kernel

private def box22604_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_7_gram1_left.bind (run row22604Orientation.signs 3 0x654084966490))).map Grid.toRows)
private def box22604_7_gram2_run0 : Option (Grid 12) := box22604_7_gram2_run0Rows.map Grid.ofRows
private theorem box22604_7_gram2_run0_eq : (box22604_7_gram1_left.bind (run row22604Orientation.signs 3 0x654084966490)) = box22604_7_gram2_run0 := by decide +kernel

private theorem box22604_7_gram2_run : box22604_7_gram1_left.bind (run row22604Orientation.signs 3 0x654084966490) = box22604_7_gram2_run0 :=
  box22604_7_gram2_run0_eq

private def box22604_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_7_gram2_run0 0 0 2 3 (33618810982068) false).map Grid.toRows)
private def box22604_7_gram2_left : Option (Grid 12) := box22604_7_gram2_leftRows.map Grid.ofRows
private theorem box22604_7_gram2_left_eq : splitChild? row22604Orientation.signs box22604_7_gram2_run0 0 0 2 3 (33618810982068) false = box22604_7_gram2_left := by decide +kernel

private def box22604_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_7_gram2_run0 0 0 2 3 (33618810982068) true).map Grid.toRows)
private def box22604_7_gram2_right : Option (Grid 12) := box22604_7_gram2_rightRows.map Grid.ofRows
private theorem box22604_7_gram2_right_eq : splitChild? row22604Orientation.signs box22604_7_gram2_run0 0 0 2 3 (33618810982068) true = box22604_7_gram2_right := by decide +kernel

private def box22604_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_7_gram2_left.bind (run row22604Orientation.signs 4 0x6152215363522130))).map Grid.toRows)
private def box22604_7_gram3_run0 : Option (Grid 12) := box22604_7_gram3_run0Rows.map Grid.ofRows
private theorem box22604_7_gram3_run0_eq : (box22604_7_gram2_left.bind (run row22604Orientation.signs 4 0x6152215363522130)) = box22604_7_gram3_run0 := by decide +kernel

private theorem box22604_7_gram3_run : box22604_7_gram2_left.bind (run row22604Orientation.signs 4 0x6152215363522130) = box22604_7_gram3_run0 :=
  box22604_7_gram3_run0_eq

private def box22604_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_7_gram3_run0 0 0 0 9 (33039783205027) false).map Grid.toRows)
private def box22604_7_gram3_left : Option (Grid 12) := box22604_7_gram3_leftRows.map Grid.ofRows
private theorem box22604_7_gram3_left_eq : splitChild? row22604Orientation.signs box22604_7_gram3_run0 0 0 0 9 (33039783205027) false = box22604_7_gram3_left := by decide +kernel

private def box22604_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_7_gram3_run0 0 0 0 9 (33039783205027) true).map Grid.toRows)
private def box22604_7_gram3_right : Option (Grid 12) := box22604_7_gram3_rightRows.map Grid.ofRows
private theorem box22604_7_gram3_right_eq : splitChild? row22604Orientation.signs box22604_7_gram3_run0 0 0 0 9 (33039783205027) true = box22604_7_gram3_right := by decide +kernel

private def box22604_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_7_gram3_left.bind (run row22604Orientation.signs 32 0x82969586658285324031983082968096928343628032423143909830829680969283436280324231403198308296809698304362803242319283986395624362423164906390439092309130))).map Grid.toRows)
private def box22604_7_gram4_run0 : Option (Grid 12) := box22604_7_gram4_run0Rows.map Grid.ofRows
private theorem box22604_7_gram4_run0_eq : (box22604_7_gram3_left.bind (run row22604Orientation.signs 32 0x82969586658285324031983082968096928343628032423143909830829680969283436280324231403198308296809698304362803242319283986395624362423164906390439092309130)) = box22604_7_gram4_run0 := by decide +kernel

private def box22604_7_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_7_gram4_run0.bind (run row22604Orientation.signs 6 0x829695866582853240319830))).map Grid.toRows)
private def box22604_7_gram4_run32 : Option (Grid 12) := box22604_7_gram4_run32Rows.map Grid.ofRows
private theorem box22604_7_gram4_run32_eq : (box22604_7_gram4_run0.bind (run row22604Orientation.signs 6 0x829695866582853240319830)) = box22604_7_gram4_run32 := by decide +kernel

private theorem box22604_7_gram4_run : box22604_7_gram3_left.bind (run row22604Orientation.signs 38 0x82969586658285324031983082968096928343628032423143909830829680969283436280324231403198308296809698304362803242319283986395624362423164906390439092309130) = box22604_7_gram4_run32 :=
  run_from_eq row22604Orientation.signs 32 6 0x82969586658285324031983082968096928343628032423143909830829680969283436280324231403198308296809698304362803242319283986395624362423164906390439092309130 box22604_7_gram4_run0_eq (box22604_7_gram4_run32_eq)

private def box22604_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_7_gram4_run32 0 0 2 3 (27382706227424) false).map Grid.toRows)
private def box22604_7_gram4_left : Option (Grid 12) := box22604_7_gram4_leftRows.map Grid.ofRows
private theorem box22604_7_gram4_left_eq : splitChild? row22604Orientation.signs box22604_7_gram4_run32 0 0 2 3 (27382706227424) false = box22604_7_gram4_left := by decide +kernel

private def box22604_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_7_gram4_run32 0 0 2 3 (27382706227424) true).map Grid.toRows)
private def box22604_7_gram4_right : Option (Grid 12) := box22604_7_gram4_rightRows.map Grid.ofRows
private theorem box22604_7_gram4_right_eq : splitChild? row22604Orientation.signs box22604_7_gram4_run32 0 0 2 3 (27382706227424) true = box22604_7_gram4_right := by decide +kernel

private def box22604_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_7_gram4_left.bind (run row22604Orientation.signs 19 0x85a6a890a095a0529586a2656582853282969283983095108296986363528032502192302130))).map Grid.toRows)
private def box22604_7_gram5_run0 : Option (Grid 12) := box22604_7_gram5_run0Rows.map Grid.ofRows
private theorem box22604_7_gram5_run0_eq : (box22604_7_gram4_left.bind (run row22604Orientation.signs 19 0x85a6a890a095a0529586a2656582853282969283983095108296986363528032502192302130)) = box22604_7_gram5_run0 := by decide +kernel

private theorem box22604_7_gram5_run : box22604_7_gram4_left.bind (run row22604Orientation.signs 19 0x85a6a890a095a0529586a2656582853282969283983095108296986363528032502192302130) = box22604_7_gram5_run0 :=
  box22604_7_gram5_run0_eq

def box22604_7_gram5 : Tree 12 := .close 19 0x85a6a890a095a0529586a2656582853282969283983095108296986363528032502192302130
private theorem box22604_7_gram5_checked : box22604_7_gram5.checkToFrom row22604Orientation.signs (fun _ => false) box22604_7_gram4_left = true :=
  Tree.checkToFrom_close_eq box22604_7_gram5_run (by decide +kernel)

private def box22604_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_7_gram4_right.bind (run row22604Orientation.signs 23 0xa086a895a09560848564849398639543436240626352634284328032325154314231532150216490439042602130))).map Grid.toRows)
private def box22604_7_gram6_run0 : Option (Grid 12) := box22604_7_gram6_run0Rows.map Grid.ofRows
private theorem box22604_7_gram6_run0_eq : (box22604_7_gram4_right.bind (run row22604Orientation.signs 23 0xa086a895a09560848564849398639543436240626352634284328032325154314231532150216490439042602130)) = box22604_7_gram6_run0 := by decide +kernel

private theorem box22604_7_gram6_run : box22604_7_gram4_right.bind (run row22604Orientation.signs 23 0xa086a895a09560848564849398639543436240626352634284328032325154314231532150216490439042602130) = box22604_7_gram6_run0 :=
  box22604_7_gram6_run0_eq

def box22604_7_gram6 : Tree 12 := .close 23 0xa086a895a09560848564849398639543436240626352634284328032325154314231532150216490439042602130
private theorem box22604_7_gram6_checked : box22604_7_gram6.checkToFrom row22604Orientation.signs (fun _ => false) box22604_7_gram4_right = true :=
  Tree.checkToFrom_close_eq box22604_7_gram6_run (by decide +kernel)

def box22604_7_gram4 : Tree 12 := .split 38 0x82969586658285324031983082968096928343628032423143909830829680969283436280324231403198308296809698304362803242319283986395624362423164906390439092309130 2 3 (27382706227424) box22604_7_gram5 box22604_7_gram6
private theorem box22604_7_gram4_checked : box22604_7_gram4.checkToFrom row22604Orientation.signs (fun _ => false) box22604_7_gram3_left = true :=
  Tree.checkToFrom_split_eq box22604_7_gram4_run box22604_7_gram4_left_eq box22604_7_gram4_right_eq box22604_7_gram5_checked box22604_7_gram6_checked

private def box22604_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_7_gram3_right.bind (run row22604Orientation.signs 32 0x81327194976421535471974153414031502164904390719497649562547197419231403164904390719440314391913091607320709461749764649043909140))).map Grid.toRows)
private def box22604_7_gram7_run0 : Option (Grid 12) := box22604_7_gram7_run0Rows.map Grid.ofRows
private theorem box22604_7_gram7_run0_eq : (box22604_7_gram3_right.bind (run row22604Orientation.signs 32 0x81327194976421535471974153414031502164904390719497649562547197419231403164904390719440314391913091607320709461749764649043909140)) = box22604_7_gram7_run0 := by decide +kernel

private theorem box22604_7_gram7_run : box22604_7_gram3_right.bind (run row22604Orientation.signs 32 0x81327194976421535471974153414031502164904390719497649562547197419231403164904390719440314391913091607320709461749764649043909140) = box22604_7_gram7_run0 :=
  box22604_7_gram7_run0_eq

private def box22604_7_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_7_gram7_run0 0 0 2 3 (27382706227424) false).map Grid.toRows)
private def box22604_7_gram7_left : Option (Grid 12) := box22604_7_gram7_leftRows.map Grid.ofRows
private theorem box22604_7_gram7_left_eq : splitChild? row22604Orientation.signs box22604_7_gram7_run0 0 0 2 3 (27382706227424) false = box22604_7_gram7_left := by decide +kernel

private def box22604_7_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_7_gram7_run0 0 0 2 3 (27382706227424) true).map Grid.toRows)
private def box22604_7_gram7_right : Option (Grid 12) := box22604_7_gram7_rightRows.map Grid.ofRows
private theorem box22604_7_gram7_right_eq : splitChild? row22604Orientation.signs box22604_7_gram7_run0 0 0 2 3 (27382706227424) true = box22604_7_gram7_right := by decide +kernel

private def box22604_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_7_gram7_left.bind (run row22604Orientation.signs 8 0xb2878721635275328132803273212130))).map Grid.toRows)
private def box22604_7_gram8_run0 : Option (Grid 12) := box22604_7_gram8_run0Rows.map Grid.ofRows
private theorem box22604_7_gram8_run0_eq : (box22604_7_gram7_left.bind (run row22604Orientation.signs 8 0xb2878721635275328132803273212130)) = box22604_7_gram8_run0 := by decide +kernel

private theorem box22604_7_gram8_run : box22604_7_gram7_left.bind (run row22604Orientation.signs 8 0xb2878721635275328132803273212130) = box22604_7_gram8_run0 :=
  box22604_7_gram8_run0_eq

private def box22604_7_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_7_gram8_run0 0 0 0 9 (38986374071150) false).map Grid.toRows)
private def box22604_7_gram8_left : Option (Grid 12) := box22604_7_gram8_leftRows.map Grid.ofRows
private theorem box22604_7_gram8_left_eq : splitChild? row22604Orientation.signs box22604_7_gram8_run0 0 0 0 9 (38986374071150) false = box22604_7_gram8_left := by decide +kernel

private def box22604_7_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_7_gram8_run0 0 0 0 9 (38986374071150) true).map Grid.toRows)
private def box22604_7_gram8_right : Option (Grid 12) := box22604_7_gram8_rightRows.map Grid.ofRows
private theorem box22604_7_gram8_right_eq : splitChild? row22604Orientation.signs box22604_7_gram8_run0 0 0 0 9 (38986374071150) true = box22604_7_gram8_right := by decide +kernel

private def box22604_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_7_gram8_left.bind (run row22604Orientation.signs 32 0x8253538285bab5a9a876a795b974b983b573b482b382b5327532b432843284619741954153415431423187217621439082967194976473648193b273b38240317321649043909830719497647364b273b382803254719741403173216490439082967194976461939863956297414031649063904390983092309130))).map Grid.toRows)
private def box22604_7_gram9_run0 : Option (Grid 12) := box22604_7_gram9_run0Rows.map Grid.ofRows
private theorem box22604_7_gram9_run0_eq : (box22604_7_gram8_left.bind (run row22604Orientation.signs 32 0x8253538285bab5a9a876a795b974b983b573b482b382b5327532b432843284619741954153415431423187217621439082967194976473648193b273b38240317321649043909830719497647364b273b382803254719741403173216490439082967194976461939863956297414031649063904390983092309130)) = box22604_7_gram9_run0 := by decide +kernel

private def box22604_7_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_7_gram9_run0.bind (run row22604Orientation.signs 30 0x8253538285bab5a9a876a795b974b983b573b482b382b5327532b432843284619741954153415431423187217621439082967194976473648193b273))).map Grid.toRows)
private def box22604_7_gram9_run32 : Option (Grid 12) := box22604_7_gram9_run32Rows.map Grid.ofRows
private theorem box22604_7_gram9_run32_eq : (box22604_7_gram9_run0.bind (run row22604Orientation.signs 30 0x8253538285bab5a9a876a795b974b983b573b482b382b5327532b432843284619741954153415431423187217621439082967194976473648193b273)) = box22604_7_gram9_run32 := by decide +kernel

private theorem box22604_7_gram9_run : box22604_7_gram8_left.bind (run row22604Orientation.signs 62 0x8253538285bab5a9a876a795b974b983b573b482b382b5327532b432843284619741954153415431423187217621439082967194976473648193b273b38240317321649043909830719497647364b273b382803254719741403173216490439082967194976461939863956297414031649063904390983092309130) = box22604_7_gram9_run32 :=
  run_from_eq row22604Orientation.signs 32 30 0x8253538285bab5a9a876a795b974b983b573b482b382b5327532b432843284619741954153415431423187217621439082967194976473648193b273b38240317321649043909830719497647364b273b382803254719741403173216490439082967194976461939863956297414031649063904390983092309130 box22604_7_gram9_run0_eq (box22604_7_gram9_run32_eq)

def box22604_7_gram9 : Tree 12 := .close 62 0x8253538285bab5a9a876a795b974b983b573b482b382b5327532b432843284619741954153415431423187217621439082967194976473648193b273b38240317321649043909830719497647364b273b382803254719741403173216490439082967194976461939863956297414031649063904390983092309130
private theorem box22604_7_gram9_checked : box22604_7_gram9.checkToFrom row22604Orientation.signs (fun _ => false) box22604_7_gram8_left = true :=
  Tree.checkToFrom_close_eq box22604_7_gram9_run (by decide +kernel)

private def box22604_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_7_gram8_right.bind (run row22604Orientation.signs 32 0x40314390a795a095a275a052547197419541543140314390a795a2757194547197419541543140314390a795719497419541a29671949764543140316490439092309130))).map Grid.toRows)
private def box22604_7_gram10_run0 : Option (Grid 12) := box22604_7_gram10_run0Rows.map Grid.ofRows
private theorem box22604_7_gram10_run0_eq : (box22604_7_gram8_right.bind (run row22604Orientation.signs 32 0x40314390a795a095a275a052547197419541543140314390a795a2757194547197419541543140314390a795719497419541a29671949764543140316490439092309130)) = box22604_7_gram10_run0 := by decide +kernel

private def box22604_7_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_7_gram10_run0.bind (run row22604Orientation.signs 2 0x40314390))).map Grid.toRows)
private def box22604_7_gram10_run32 : Option (Grid 12) := box22604_7_gram10_run32Rows.map Grid.ofRows
private theorem box22604_7_gram10_run32_eq : (box22604_7_gram10_run0.bind (run row22604Orientation.signs 2 0x40314390)) = box22604_7_gram10_run32 := by decide +kernel

private theorem box22604_7_gram10_run : box22604_7_gram8_right.bind (run row22604Orientation.signs 34 0x40314390a795a095a275a052547197419541543140314390a795a2757194547197419541543140314390a795719497419541a29671949764543140316490439092309130) = box22604_7_gram10_run32 :=
  run_from_eq row22604Orientation.signs 32 2 0x40314390a795a095a275a052547197419541543140314390a795a2757194547197419541543140314390a795719497419541a29671949764543140316490439092309130 box22604_7_gram10_run0_eq (box22604_7_gram10_run32_eq)

private def box22604_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_7_gram10_run32 0 0 2 3 (24264653850102) false).map Grid.toRows)
private def box22604_7_gram10_left : Option (Grid 12) := box22604_7_gram10_leftRows.map Grid.ofRows
private theorem box22604_7_gram10_left_eq : splitChild? row22604Orientation.signs box22604_7_gram10_run32 0 0 2 3 (24264653850102) false = box22604_7_gram10_left := by decide +kernel

private def box22604_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_7_gram10_run32 0 0 2 3 (24264653850102) true).map Grid.toRows)
private def box22604_7_gram10_right : Option (Grid 12) := box22604_7_gram10_rightRows.map Grid.ofRows
private theorem box22604_7_gram10_right_eq : splitChild? row22604Orientation.signs box22604_7_gram10_run32 0 0 2 3 (24264653850102) true = box22604_7_gram10_right := by decide +kernel

private def box22604_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_7_gram10_left.bind (run row22604Orientation.signs 12 0x83528532825185a6a8906540a0959562a052502192302130))).map Grid.toRows)
private def box22604_7_gram11_run0 : Option (Grid 12) := box22604_7_gram11_run0Rows.map Grid.ofRows
private theorem box22604_7_gram11_run0_eq : (box22604_7_gram10_left.bind (run row22604Orientation.signs 12 0x83528532825185a6a8906540a0959562a052502192302130)) = box22604_7_gram11_run0 := by decide +kernel

private theorem box22604_7_gram11_run : box22604_7_gram10_left.bind (run row22604Orientation.signs 12 0x83528532825185a6a8906540a0959562a052502192302130) = box22604_7_gram11_run0 :=
  box22604_7_gram11_run0_eq

def box22604_7_gram11 : Tree 12 := .close 12 0x83528532825185a6a8906540a0959562a052502192302130
private theorem box22604_7_gram11_checked : box22604_7_gram11.checkToFrom row22604Orientation.signs (fun _ => false) box22604_7_gram10_left = true :=
  Tree.checkToFrom_close_eq box22604_7_gram11_run (by decide +kernel)

private def box22604_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_7_gram10_right.bind (run row22604Orientation.signs 28 0xa283a263a253a382a89098608296a395a295a095a275a3549562a3626352a05298327532803295315431923173215321a490439092302130))).map Grid.toRows)
private def box22604_7_gram12_run0 : Option (Grid 12) := box22604_7_gram12_run0Rows.map Grid.ofRows
private theorem box22604_7_gram12_run0_eq : (box22604_7_gram10_right.bind (run row22604Orientation.signs 28 0xa283a263a253a382a89098608296a395a295a095a275a3549562a3626352a05298327532803295315431923173215321a490439092302130)) = box22604_7_gram12_run0 := by decide +kernel

private theorem box22604_7_gram12_run : box22604_7_gram10_right.bind (run row22604Orientation.signs 28 0xa283a263a253a382a89098608296a395a295a095a275a3549562a3626352a05298327532803295315431923173215321a490439092302130) = box22604_7_gram12_run0 :=
  box22604_7_gram12_run0_eq

def box22604_7_gram12 : Tree 12 := .close 28 0xa283a263a253a382a89098608296a395a295a095a275a3549562a3626352a05298327532803295315431923173215321a490439092302130
private theorem box22604_7_gram12_checked : box22604_7_gram12.checkToFrom row22604Orientation.signs (fun _ => false) box22604_7_gram10_right = true :=
  Tree.checkToFrom_close_eq box22604_7_gram12_run (by decide +kernel)

def box22604_7_gram10 : Tree 12 := .split 34 0x40314390a795a095a275a052547197419541543140314390a795a2757194547197419541543140314390a795719497419541a29671949764543140316490439092309130 2 3 (24264653850102) box22604_7_gram11 box22604_7_gram12
private theorem box22604_7_gram10_checked : box22604_7_gram10.checkToFrom row22604Orientation.signs (fun _ => false) box22604_7_gram8_right = true :=
  Tree.checkToFrom_split_eq box22604_7_gram10_run box22604_7_gram10_left_eq box22604_7_gram10_right_eq box22604_7_gram11_checked box22604_7_gram12_checked

def box22604_7_gram8 : Tree 12 := .split 8 0xb2878721635275328132803273212130 0 9 (38986374071150) box22604_7_gram9 box22604_7_gram10
private theorem box22604_7_gram8_checked : box22604_7_gram8.checkToFrom row22604Orientation.signs (fun _ => false) box22604_7_gram7_left = true :=
  Tree.checkToFrom_split_eq box22604_7_gram8_run box22604_7_gram8_left_eq box22604_7_gram8_right_eq box22604_7_gram9_checked box22604_7_gram10_checked

private def box22604_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_7_gram7_right.bind (run row22604Orientation.signs 32 0xb9a5a985b9749764b983b5739753b453b3829562b53285327532325195315431923176218521732153214390a980986021306120b2878296a09571949764986397532153b382956263529832753281328032325195319231403187217321532150216490439065402130))).map Grid.toRows)
private def box22604_7_gram13_run0 : Option (Grid 12) := box22604_7_gram13_run0Rows.map Grid.ofRows
private theorem box22604_7_gram13_run0_eq : (box22604_7_gram7_right.bind (run row22604Orientation.signs 32 0xb9a5a985b9749764b983b5739753b453b3829562b53285327532325195315431923176218521732153214390a980986021306120b2878296a09571949764986397532153b382956263529832753281328032325195319231403187217321532150216490439065402130)) = box22604_7_gram13_run0 := by decide +kernel

private def box22604_7_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_7_gram13_run0.bind (run row22604Orientation.signs 21 0xb9a5a985b9749764b983b5739753b453b3829562b5328532753232519531543192317621852173215321))).map Grid.toRows)
private def box22604_7_gram13_run32 : Option (Grid 12) := box22604_7_gram13_run32Rows.map Grid.ofRows
private theorem box22604_7_gram13_run32_eq : (box22604_7_gram13_run0.bind (run row22604Orientation.signs 21 0xb9a5a985b9749764b983b5739753b453b3829562b5328532753232519531543192317621852173215321)) = box22604_7_gram13_run32 := by decide +kernel

private theorem box22604_7_gram13_run : box22604_7_gram7_right.bind (run row22604Orientation.signs 53 0xb9a5a985b9749764b983b5739753b453b3829562b53285327532325195315431923176218521732153214390a980986021306120b2878296a09571949764986397532153b382956263529832753281328032325195319231403187217321532150216490439065402130) = box22604_7_gram13_run32 :=
  run_from_eq row22604Orientation.signs 32 21 0xb9a5a985b9749764b983b5739753b453b3829562b53285327532325195315431923176218521732153214390a980986021306120b2878296a09571949764986397532153b382956263529832753281328032325195319231403187217321532150216490439065402130 box22604_7_gram13_run0_eq (box22604_7_gram13_run32_eq)

def box22604_7_gram13 : Tree 12 := .close 53 0xb9a5a985b9749764b983b5739753b453b3829562b53285327532325195315431923176218521732153214390a980986021306120b2878296a09571949764986397532153b382956263529832753281328032325195319231403187217321532150216490439065402130
private theorem box22604_7_gram13_checked : box22604_7_gram13.checkToFrom row22604Orientation.signs (fun _ => false) box22604_7_gram7_right = true :=
  Tree.checkToFrom_close_eq box22604_7_gram13_run (by decide +kernel)

def box22604_7_gram7 : Tree 12 := .split 32 0x81327194976421535471974153414031502164904390719497649562547197419231403164904390719440314391913091607320709461749764649043909140 2 3 (27382706227424) box22604_7_gram8 box22604_7_gram13
private theorem box22604_7_gram7_checked : box22604_7_gram7.checkToFrom row22604Orientation.signs (fun _ => false) box22604_7_gram3_right = true :=
  Tree.checkToFrom_split_eq box22604_7_gram7_run box22604_7_gram7_left_eq box22604_7_gram7_right_eq box22604_7_gram8_checked box22604_7_gram13_checked

def box22604_7_gram3 : Tree 12 := .split 4 0x6152215363522130 0 9 (33039783205027) box22604_7_gram4 box22604_7_gram7
private theorem box22604_7_gram3_checked : box22604_7_gram3.checkToFrom row22604Orientation.signs (fun _ => false) box22604_7_gram2_left = true :=
  Tree.checkToFrom_split_eq box22604_7_gram3_run box22604_7_gram3_left_eq box22604_7_gram3_right_eq box22604_7_gram4_checked box22604_7_gram7_checked

private def box22604_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_7_gram2_right.bind (run row22604Orientation.signs 2 0x50212130))).map Grid.toRows)
private def box22604_7_gram14_run0 : Option (Grid 12) := box22604_7_gram14_run0Rows.map Grid.ofRows
private theorem box22604_7_gram14_run0_eq : (box22604_7_gram2_right.bind (run row22604Orientation.signs 2 0x50212130)) = box22604_7_gram14_run0 := by decide +kernel

private theorem box22604_7_gram14_run : box22604_7_gram2_right.bind (run row22604Orientation.signs 2 0x50212130) = box22604_7_gram14_run0 :=
  box22604_7_gram14_run0_eq

def box22604_7_gram14 : Tree 12 := .close 2 0x50212130
private theorem box22604_7_gram14_checked : box22604_7_gram14.checkToFrom row22604Orientation.signs (fun _ => false) box22604_7_gram2_right = true :=
  Tree.checkToFrom_close_eq box22604_7_gram14_run (by decide +kernel)

def box22604_7_gram2 : Tree 12 := .split 3 0x654084966490 2 3 (33618810982068) box22604_7_gram3 box22604_7_gram14
private theorem box22604_7_gram2_checked : box22604_7_gram2.checkToFrom row22604Orientation.signs (fun _ => false) box22604_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box22604_7_gram2_run box22604_7_gram2_left_eq box22604_7_gram2_right_eq box22604_7_gram3_checked box22604_7_gram14_checked

private def box22604_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_7_gram1_right.bind (run row22604Orientation.signs 7 0x719443919130a496976464909140))).map Grid.toRows)
private def box22604_7_gram15_run0 : Option (Grid 12) := box22604_7_gram15_run0Rows.map Grid.ofRows
private theorem box22604_7_gram15_run0_eq : (box22604_7_gram1_right.bind (run row22604Orientation.signs 7 0x719443919130a496976464909140)) = box22604_7_gram15_run0 := by decide +kernel

private theorem box22604_7_gram15_run : box22604_7_gram1_right.bind (run row22604Orientation.signs 7 0x719443919130a496976464909140) = box22604_7_gram15_run0 :=
  box22604_7_gram15_run0_eq

private def box22604_7_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_7_gram15_run0 0 0 2 3 (33618810982068) false).map Grid.toRows)
private def box22604_7_gram15_left : Option (Grid 12) := box22604_7_gram15_leftRows.map Grid.ofRows
private theorem box22604_7_gram15_left_eq : splitChild? row22604Orientation.signs box22604_7_gram15_run0 0 0 2 3 (33618810982068) false = box22604_7_gram15_left := by decide +kernel

private def box22604_7_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_7_gram15_run0 0 0 2 3 (33618810982068) true).map Grid.toRows)
private def box22604_7_gram15_right : Option (Grid 12) := box22604_7_gram15_rightRows.map Grid.ofRows
private theorem box22604_7_gram15_right_eq : splitChild? row22604Orientation.signs box22604_7_gram15_run0 0 0 2 3 (33618810982068) true = box22604_7_gram15_right := by decide +kernel

private def box22604_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_7_gram15_left.bind (run row22604Orientation.signs 9 0xa275a0527532803243517341502143902130))).map Grid.toRows)
private def box22604_7_gram16_run0 : Option (Grid 12) := box22604_7_gram16_run0Rows.map Grid.ofRows
private theorem box22604_7_gram16_run0_eq : (box22604_7_gram15_left.bind (run row22604Orientation.signs 9 0xa275a0527532803243517341502143902130)) = box22604_7_gram16_run0 := by decide +kernel

private theorem box22604_7_gram16_run : box22604_7_gram15_left.bind (run row22604Orientation.signs 9 0xa275a0527532803243517341502143902130) = box22604_7_gram16_run0 :=
  box22604_7_gram16_run0_eq

private def box22604_7_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_7_gram16_run0 0 0 0 9 (56826146669521) false).map Grid.toRows)
private def box22604_7_gram16_left : Option (Grid 12) := box22604_7_gram16_leftRows.map Grid.ofRows
private theorem box22604_7_gram16_left_eq : splitChild? row22604Orientation.signs box22604_7_gram16_run0 0 0 0 9 (56826146669521) false = box22604_7_gram16_left := by decide +kernel

private def box22604_7_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_7_gram16_run0 0 0 0 9 (56826146669521) true).map Grid.toRows)
private def box22604_7_gram16_right : Option (Grid 12) := box22604_7_gram16_rightRows.map Grid.ofRows
private theorem box22604_7_gram16_right_eq : splitChild? row22604Orientation.signs box22604_7_gram16_run0 0 0 0 9 (56826146669521) true = box22604_7_gram16_right := by decide +kernel

private def box22604_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_7_gram16_left.bind (run row22604Orientation.signs 18 0x403143902153954153414031439054714031439040314390719497644031649043909130))).map Grid.toRows)
private def box22604_7_gram17_run0 : Option (Grid 12) := box22604_7_gram17_run0Rows.map Grid.ofRows
private theorem box22604_7_gram17_run0_eq : (box22604_7_gram16_left.bind (run row22604Orientation.signs 18 0x403143902153954153414031439054714031439040314390719497644031649043909130)) = box22604_7_gram17_run0 := by decide +kernel

private theorem box22604_7_gram17_run : box22604_7_gram16_left.bind (run row22604Orientation.signs 18 0x403143902153954153414031439054714031439040314390719497644031649043909130) = box22604_7_gram17_run0 :=
  box22604_7_gram17_run0_eq

private def box22604_7_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_7_gram17_run0 0 0 2 3 (27382706227424) false).map Grid.toRows)
private def box22604_7_gram17_left : Option (Grid 12) := box22604_7_gram17_leftRows.map Grid.ofRows
private theorem box22604_7_gram17_left_eq : splitChild? row22604Orientation.signs box22604_7_gram17_run0 0 0 2 3 (27382706227424) false = box22604_7_gram17_left := by decide +kernel

private def box22604_7_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_7_gram17_run0 0 0 2 3 (27382706227424) true).map Grid.toRows)
private def box22604_7_gram17_right : Option (Grid 12) := box22604_7_gram17_rightRows.map Grid.ofRows
private theorem box22604_7_gram17_right_eq : splitChild? row22604Orientation.signs box22604_7_gram17_run0 0 0 2 3 (27382706227424) true = box22604_7_gram17_right := by decide +kernel

private def box22604_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_7_gram17_left.bind (run row22604Orientation.signs 11 0xa052a296a27585327532803273215021654092302130))).map Grid.toRows)
private def box22604_7_gram18_run0 : Option (Grid 12) := box22604_7_gram18_run0Rows.map Grid.ofRows
private theorem box22604_7_gram18_run0_eq : (box22604_7_gram17_left.bind (run row22604Orientation.signs 11 0xa052a296a27585327532803273215021654092302130)) = box22604_7_gram18_run0 := by decide +kernel

private theorem box22604_7_gram18_run : box22604_7_gram17_left.bind (run row22604Orientation.signs 11 0xa052a296a27585327532803273215021654092302130) = box22604_7_gram18_run0 :=
  box22604_7_gram18_run0_eq

private def box22604_7_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_7_gram18_run0 0 0 0 9 (50879555803397) false).map Grid.toRows)
private def box22604_7_gram18_left : Option (Grid 12) := box22604_7_gram18_leftRows.map Grid.ofRows
private theorem box22604_7_gram18_left_eq : splitChild? row22604Orientation.signs box22604_7_gram18_run0 0 0 0 9 (50879555803397) false = box22604_7_gram18_left := by decide +kernel

private def box22604_7_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_7_gram18_run0 0 0 0 9 (50879555803397) true).map Grid.toRows)
private def box22604_7_gram18_right : Option (Grid 12) := box22604_7_gram18_rightRows.map Grid.ofRows
private theorem box22604_7_gram18_right_eq : splitChild? row22604Orientation.signs box22604_7_gram18_run0 0 0 0 9 (50879555803397) true = box22604_7_gram18_right := by decide +kernel

private def box22604_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_7_gram18_left.bind (run row22604Orientation.signs 12 0x8253538285a6a8906540a095954154314031649043909130))).map Grid.toRows)
private def box22604_7_gram19_run0 : Option (Grid 12) := box22604_7_gram19_run0Rows.map Grid.ofRows
private theorem box22604_7_gram19_run0_eq : (box22604_7_gram18_left.bind (run row22604Orientation.signs 12 0x8253538285a6a8906540a095954154314031649043909130)) = box22604_7_gram19_run0 := by decide +kernel

private theorem box22604_7_gram19_run : box22604_7_gram18_left.bind (run row22604Orientation.signs 12 0x8253538285a6a8906540a095954154314031649043909130) = box22604_7_gram19_run0 :=
  box22604_7_gram19_run0_eq

def box22604_7_gram19 : Tree 12 := .close 12 0x8253538285a6a8906540a095954154314031649043909130
private theorem box22604_7_gram19_checked : box22604_7_gram19.checkToFrom row22604Orientation.signs (fun _ => false) box22604_7_gram18_left = true :=
  Tree.checkToFrom_close_eq box22604_7_gram19_run (by decide +kernel)

private def box22604_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_7_gram18_right.bind (run row22604Orientation.signs 25 0x90838053538285a68296809698a595415431a8904390654085a6a0959832953192314031a890649043909540983092309130))).map Grid.toRows)
private def box22604_7_gram20_run0 : Option (Grid 12) := box22604_7_gram20_run0Rows.map Grid.ofRows
private theorem box22604_7_gram20_run0_eq : (box22604_7_gram18_right.bind (run row22604Orientation.signs 25 0x90838053538285a68296809698a595415431a8904390654085a6a0959832953192314031a890649043909540983092309130)) = box22604_7_gram20_run0 := by decide +kernel

private theorem box22604_7_gram20_run : box22604_7_gram18_right.bind (run row22604Orientation.signs 25 0x90838053538285a68296809698a595415431a8904390654085a6a0959832953192314031a890649043909540983092309130) = box22604_7_gram20_run0 :=
  box22604_7_gram20_run0_eq

def box22604_7_gram20 : Tree 12 := .close 25 0x90838053538285a68296809698a595415431a8904390654085a6a0959832953192314031a890649043909540983092309130
private theorem box22604_7_gram20_checked : box22604_7_gram20.checkToFrom row22604Orientation.signs (fun _ => false) box22604_7_gram18_right = true :=
  Tree.checkToFrom_close_eq box22604_7_gram20_run (by decide +kernel)

def box22604_7_gram18 : Tree 12 := .split 11 0xa052a296a27585327532803273215021654092302130 0 9 (50879555803397) box22604_7_gram19 box22604_7_gram20
private theorem box22604_7_gram18_checked : box22604_7_gram18.checkToFrom row22604Orientation.signs (fun _ => false) box22604_7_gram17_left = true :=
  Tree.checkToFrom_split_eq box22604_7_gram18_run box22604_7_gram18_left_eq box22604_7_gram18_right_eq box22604_7_gram19_checked box22604_7_gram20_checked

private def box22604_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_7_gram17_right.bind (run row22604Orientation.signs 26 0xa283a253a382a890a390a290a9809860a34092308296a095a362635298328032503232519531923153215021a490439065402130))).map Grid.toRows)
private def box22604_7_gram21_run0 : Option (Grid 12) := box22604_7_gram21_run0Rows.map Grid.ofRows
private theorem box22604_7_gram21_run0_eq : (box22604_7_gram17_right.bind (run row22604Orientation.signs 26 0xa283a253a382a890a390a290a9809860a34092308296a095a362635298328032503232519531923153215021a490439065402130)) = box22604_7_gram21_run0 := by decide +kernel

private theorem box22604_7_gram21_run : box22604_7_gram17_right.bind (run row22604Orientation.signs 26 0xa283a253a382a890a390a290a9809860a34092308296a095a362635298328032503232519531923153215021a490439065402130) = box22604_7_gram21_run0 :=
  box22604_7_gram21_run0_eq

def box22604_7_gram21 : Tree 12 := .close 26 0xa283a253a382a890a390a290a9809860a34092308296a095a362635298328032503232519531923153215021a490439065402130
private theorem box22604_7_gram21_checked : box22604_7_gram21.checkToFrom row22604Orientation.signs (fun _ => false) box22604_7_gram17_right = true :=
  Tree.checkToFrom_close_eq box22604_7_gram21_run (by decide +kernel)

def box22604_7_gram17 : Tree 12 := .split 18 0x403143902153954153414031439054714031439040314390719497644031649043909130 2 3 (27382706227424) box22604_7_gram18 box22604_7_gram21
private theorem box22604_7_gram17_checked : box22604_7_gram17.checkToFrom row22604Orientation.signs (fun _ => false) box22604_7_gram16_left = true :=
  Tree.checkToFrom_split_eq box22604_7_gram17_run box22604_7_gram17_left_eq box22604_7_gram17_right_eq box22604_7_gram18_checked box22604_7_gram21_checked

private def box22604_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_7_gram16_right.bind (run row22604Orientation.signs 31 0xa283a253a386a395a890a360a0956352954195315431503143906540534140314390a05254714031a2967194975343919741954153415431439092309130))).map Grid.toRows)
private def box22604_7_gram22_run0 : Option (Grid 12) := box22604_7_gram22_run0Rows.map Grid.ofRows
private theorem box22604_7_gram22_run0_eq : (box22604_7_gram16_right.bind (run row22604Orientation.signs 31 0xa283a253a386a395a890a360a0956352954195315431503143906540534140314390a05254714031a2967194975343919741954153415431439092309130)) = box22604_7_gram22_run0 := by decide +kernel

private theorem box22604_7_gram22_run : box22604_7_gram16_right.bind (run row22604Orientation.signs 31 0xa283a253a386a395a890a360a0956352954195315431503143906540534140314390a05254714031a2967194975343919741954153415431439092309130) = box22604_7_gram22_run0 :=
  box22604_7_gram22_run0_eq

def box22604_7_gram22 : Tree 12 := .close 31 0xa283a253a386a395a890a360a0956352954195315431503143906540534140314390a05254714031a2967194975343919741954153415431439092309130
private theorem box22604_7_gram22_checked : box22604_7_gram22.checkToFrom row22604Orientation.signs (fun _ => false) box22604_7_gram16_right = true :=
  Tree.checkToFrom_close_eq box22604_7_gram22_run (by decide +kernel)

def box22604_7_gram16 : Tree 12 := .split 9 0xa275a0527532803243517341502143902130 0 9 (56826146669521) box22604_7_gram17 box22604_7_gram22
private theorem box22604_7_gram16_checked : box22604_7_gram16.checkToFrom row22604Orientation.signs (fun _ => false) box22604_7_gram15_left = true :=
  Tree.checkToFrom_split_eq box22604_7_gram16_run box22604_7_gram16_left_eq box22604_7_gram16_right_eq box22604_7_gram17_checked box22604_7_gram22_checked

private def box22604_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_7_gram15_right.bind (run row22604Orientation.signs 2 0x50212130))).map Grid.toRows)
private def box22604_7_gram23_run0 : Option (Grid 12) := box22604_7_gram23_run0Rows.map Grid.ofRows
private theorem box22604_7_gram23_run0_eq : (box22604_7_gram15_right.bind (run row22604Orientation.signs 2 0x50212130)) = box22604_7_gram23_run0 := by decide +kernel

private theorem box22604_7_gram23_run : box22604_7_gram15_right.bind (run row22604Orientation.signs 2 0x50212130) = box22604_7_gram23_run0 :=
  box22604_7_gram23_run0_eq

def box22604_7_gram23 : Tree 12 := .close 2 0x50212130
private theorem box22604_7_gram23_checked : box22604_7_gram23.checkToFrom row22604Orientation.signs (fun _ => false) box22604_7_gram15_right = true :=
  Tree.checkToFrom_close_eq box22604_7_gram23_run (by decide +kernel)

def box22604_7_gram15 : Tree 12 := .split 7 0x719443919130a496976464909140 2 3 (33618810982068) box22604_7_gram16 box22604_7_gram23
private theorem box22604_7_gram15_checked : box22604_7_gram15.checkToFrom row22604Orientation.signs (fun _ => false) box22604_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box22604_7_gram15_run box22604_7_gram15_left_eq box22604_7_gram15_right_eq box22604_7_gram16_checked box22604_7_gram23_checked

def box22604_7_gram1 : Tree 12 := .split 2 0x50212130 0 9 (44932964937274) box22604_7_gram2 box22604_7_gram15
private theorem box22604_7_gram1_checked : box22604_7_gram1.checkToFrom row22604Orientation.signs (fun _ => false) box22604_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box22604_7_gram1_run box22604_7_gram1_left_eq box22604_7_gram1_right_eq box22604_7_gram2_checked box22604_7_gram15_checked

private def box22604_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_7_gram0_right.bind (run row22604Orientation.signs 1 0x3120))).map Grid.toRows)
private def box22604_7_gram24_run0 : Option (Grid 12) := box22604_7_gram24_run0Rows.map Grid.ofRows
private theorem box22604_7_gram24_run0_eq : (box22604_7_gram0_right.bind (run row22604Orientation.signs 1 0x3120)) = box22604_7_gram24_run0 := by decide +kernel

private theorem box22604_7_gram24_run : box22604_7_gram0_right.bind (run row22604Orientation.signs 1 0x3120) = box22604_7_gram24_run0 :=
  box22604_7_gram24_run0_eq

def box22604_7_gram24 : Tree 12 := .close 1 0x3120
private theorem box22604_7_gram24_checked : box22604_7_gram24.checkToFrom row22604Orientation.signs (fun _ => false) box22604_7_gram0_right = true :=
  Tree.checkToFrom_close_eq box22604_7_gram24_run (by decide +kernel)

def box22604_7_gram0 : Tree 12 := .split 10 0x215354713210a475715421537351853121303210 2 3 (46091020491356) box22604_7_gram1 box22604_7_gram24
private theorem box22604_7_gram0_checked : box22604_7_gram0.checkToFrom row22604Orientation.signs (fun _ => false) box22604_7_start = true :=
  Tree.checkToFrom_split_eq box22604_7_gram0_run box22604_7_gram0_left_eq box22604_7_gram0_right_eq box22604_7_gram1_checked box22604_7_gram24_checked

def box22604_7 : CoherenceTree 12 := .box box22604_7_gram0

theorem box22604_7_checked : box22604_7.withAngles row22604Pattern row22604Orientation.signs row22604Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22604Pattern) (s := row22604Orientation.signs) (cuts := row22604Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box22604_7_gram0)
    box22604_7_start_eq box22604_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
