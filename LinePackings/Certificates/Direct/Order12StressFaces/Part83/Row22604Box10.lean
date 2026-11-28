module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part83.Row22604Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part83.Row22604Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22604 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22604_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22604Pattern row22604Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box22604_10_start : Option (Grid 12) := box22604_10_startRows.map Grid.ofRows
private theorem box22604_10_start_eq : (some (angleStart row22604Pattern row22604Cuts (207482242207841, 207851678114774))) = box22604_10_start := by decide +kernel

private def box22604_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_10_start.bind (run row22604Orientation.signs 10 0x2153547132107154215373827351853132802130))).map Grid.toRows)
private def box22604_10_gram0_run0 : Option (Grid 12) := box22604_10_gram0_run0Rows.map Grid.ofRows
private theorem box22604_10_gram0_run0_eq : (box22604_10_start.bind (run row22604Orientation.signs 10 0x2153547132107154215373827351853132802130)) = box22604_10_gram0_run0 := by decide +kernel

private theorem box22604_10_gram0_run : box22604_10_start.bind (run row22604Orientation.signs 10 0x2153547132107154215373827351853132802130) = box22604_10_gram0_run0 :=
  box22604_10_gram0_run0_eq

private def box22604_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_10_gram0_run0 0 0 2 3 (49685788829896) false).map Grid.toRows)
private def box22604_10_gram0_left : Option (Grid 12) := box22604_10_gram0_leftRows.map Grid.ofRows
private theorem box22604_10_gram0_left_eq : splitChild? row22604Orientation.signs box22604_10_gram0_run0 0 0 2 3 (49685788829896) false = box22604_10_gram0_left := by decide +kernel

private def box22604_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_10_gram0_run0 0 0 2 3 (49685788829896) true).map Grid.toRows)
private def box22604_10_gram0_right : Option (Grid 12) := box22604_10_gram0_rightRows.map Grid.ofRows
private theorem box22604_10_gram0_right_eq : splitChild? row22604Orientation.signs box22604_10_gram0_run0 0 0 2 3 (49685788829896) true = box22604_10_gram0_right := by decide +kernel

private theorem box22604_10_gram1_run : box22604_10_gram0_left.bind (run row22604Orientation.signs 0 0x0) = box22604_10_gram0_left :=
  run_from_zero row22604Orientation.signs 0 box22604_10_gram0_left

private def box22604_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_10_gram0_left 0 0 0 9 (48044021224275) false).map Grid.toRows)
private def box22604_10_gram1_left : Option (Grid 12) := box22604_10_gram1_leftRows.map Grid.ofRows
private theorem box22604_10_gram1_left_eq : splitChild? row22604Orientation.signs box22604_10_gram0_left 0 0 0 9 (48044021224275) false = box22604_10_gram1_left := by decide +kernel

private def box22604_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_10_gram0_left 0 0 0 9 (48044021224275) true).map Grid.toRows)
private def box22604_10_gram1_right : Option (Grid 12) := box22604_10_gram1_rightRows.map Grid.ofRows
private theorem box22604_10_gram1_right_eq : splitChild? row22604Orientation.signs box22604_10_gram0_left 0 0 0 9 (48044021224275) true = box22604_10_gram1_right := by decide +kernel

private def box22604_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_10_gram1_left.bind (run row22604Orientation.signs 2 0x84966490))).map Grid.toRows)
private def box22604_10_gram2_run0 : Option (Grid 12) := box22604_10_gram2_run0Rows.map Grid.ofRows
private theorem box22604_10_gram2_run0_eq : (box22604_10_gram1_left.bind (run row22604Orientation.signs 2 0x84966490)) = box22604_10_gram2_run0 := by decide +kernel

private theorem box22604_10_gram2_run : box22604_10_gram1_left.bind (run row22604Orientation.signs 2 0x84966490) = box22604_10_gram2_run0 :=
  box22604_10_gram2_run0_eq

private def box22604_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_10_gram2_run0 0 0 2 3 (37045753847073) false).map Grid.toRows)
private def box22604_10_gram2_left : Option (Grid 12) := box22604_10_gram2_leftRows.map Grid.ofRows
private theorem box22604_10_gram2_left_eq : splitChild? row22604Orientation.signs box22604_10_gram2_run0 0 0 2 3 (37045753847073) false = box22604_10_gram2_left := by decide +kernel

private def box22604_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_10_gram2_run0 0 0 2 3 (37045753847073) true).map Grid.toRows)
private def box22604_10_gram2_right : Option (Grid 12) := box22604_10_gram2_rightRows.map Grid.ofRows
private theorem box22604_10_gram2_right_eq : splitChild? row22604Orientation.signs box22604_10_gram2_run0 0 0 2 3 (37045753847073) true = box22604_10_gram2_right := by decide +kernel

private def box22604_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_10_gram2_left.bind (run row22604Orientation.signs 2 0x50212130))).map Grid.toRows)
private def box22604_10_gram3_run0 : Option (Grid 12) := box22604_10_gram3_run0Rows.map Grid.ofRows
private theorem box22604_10_gram3_run0_eq : (box22604_10_gram2_left.bind (run row22604Orientation.signs 2 0x50212130)) = box22604_10_gram3_run0 := by decide +kernel

private theorem box22604_10_gram3_run : box22604_10_gram2_left.bind (run row22604Orientation.signs 2 0x50212130) = box22604_10_gram3_run0 :=
  box22604_10_gram3_run0_eq

private def box22604_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_10_gram3_run0 0 0 0 9 (36224870044262) false).map Grid.toRows)
private def box22604_10_gram3_left : Option (Grid 12) := box22604_10_gram3_leftRows.map Grid.ofRows
private theorem box22604_10_gram3_left_eq : splitChild? row22604Orientation.signs box22604_10_gram3_run0 0 0 0 9 (36224870044262) false = box22604_10_gram3_left := by decide +kernel

private def box22604_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_10_gram3_run0 0 0 0 9 (36224870044262) true).map Grid.toRows)
private def box22604_10_gram3_right : Option (Grid 12) := box22604_10_gram3_rightRows.map Grid.ofRows
private theorem box22604_10_gram3_right_eq : splitChild? row22604Orientation.signs box22604_10_gram3_run0 0 0 0 9 (36224870044262) true = box22604_10_gram3_right := by decide +kernel

private def box22604_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_10_gram3_left.bind (run row22604Orientation.signs 5 0x65406194649063909130))).map Grid.toRows)
private def box22604_10_gram4_run0 : Option (Grid 12) := box22604_10_gram4_run0Rows.map Grid.ofRows
private theorem box22604_10_gram4_run0_eq : (box22604_10_gram3_left.bind (run row22604Orientation.signs 5 0x65406194649063909130)) = box22604_10_gram4_run0 := by decide +kernel

private theorem box22604_10_gram4_run : box22604_10_gram3_left.bind (run row22604Orientation.signs 5 0x65406194649063909130) = box22604_10_gram4_run0 :=
  box22604_10_gram4_run0_eq

private def box22604_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_10_gram4_run0 0 0 2 3 (30725736355661) false).map Grid.toRows)
private def box22604_10_gram4_left : Option (Grid 12) := box22604_10_gram4_leftRows.map Grid.ofRows
private theorem box22604_10_gram4_left_eq : splitChild? row22604Orientation.signs box22604_10_gram4_run0 0 0 2 3 (30725736355661) false = box22604_10_gram4_left := by decide +kernel

private def box22604_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_10_gram4_run0 0 0 2 3 (30725736355661) true).map Grid.toRows)
private def box22604_10_gram4_right : Option (Grid 12) := box22604_10_gram4_rightRows.map Grid.ofRows
private theorem box22604_10_gram4_right_eq : splitChild? row22604Orientation.signs box22604_10_gram4_run0 0 0 2 3 (30725736355661) true = box22604_10_gram4_right := by decide +kernel

private def box22604_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_10_gram4_left.bind (run row22604Orientation.signs 23 0x80328296403198309283658243628532803242314390916082966190918098309863635261528032502192302130))).map Grid.toRows)
private def box22604_10_gram5_run0 : Option (Grid 12) := box22604_10_gram5_run0Rows.map Grid.ofRows
private theorem box22604_10_gram5_run0_eq : (box22604_10_gram4_left.bind (run row22604Orientation.signs 23 0x80328296403198309283658243628532803242314390916082966190918098309863635261528032502192302130)) = box22604_10_gram5_run0 := by decide +kernel

private theorem box22604_10_gram5_run : box22604_10_gram4_left.bind (run row22604Orientation.signs 23 0x80328296403198309283658243628532803242314390916082966190918098309863635261528032502192302130) = box22604_10_gram5_run0 :=
  box22604_10_gram5_run0_eq

private def box22604_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_10_gram5_run0 0 0 0 9 (30315294454256) false).map Grid.toRows)
private def box22604_10_gram5_left : Option (Grid 12) := box22604_10_gram5_leftRows.map Grid.ofRows
private theorem box22604_10_gram5_left_eq : splitChild? row22604Orientation.signs box22604_10_gram5_run0 0 0 0 9 (30315294454256) false = box22604_10_gram5_left := by decide +kernel

private def box22604_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_10_gram5_run0 0 0 0 9 (30315294454256) true).map Grid.toRows)
private def box22604_10_gram5_right : Option (Grid 12) := box22604_10_gram5_rightRows.map Grid.ofRows
private theorem box22604_10_gram5_right_eq : splitChild? row22604Orientation.signs box22604_10_gram5_run0 0 0 0 9 (30315294454256) true = box22604_10_gram5_right := by decide +kernel

private def box22604_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_10_gram5_left.bind (run row22604Orientation.signs 14 0x85a6a895a893a362853282969586a386a26598636532639098309530))).map Grid.toRows)
private def box22604_10_gram6_run0 : Option (Grid 12) := box22604_10_gram6_run0Rows.map Grid.ofRows
private theorem box22604_10_gram6_run0_eq : (box22604_10_gram5_left.bind (run row22604Orientation.signs 14 0x85a6a895a893a362853282969586a386a26598636532639098309530)) = box22604_10_gram6_run0 := by decide +kernel

private theorem box22604_10_gram6_run : box22604_10_gram5_left.bind (run row22604Orientation.signs 14 0x85a6a895a893a362853282969586a386a26598636532639098309530) = box22604_10_gram6_run0 :=
  box22604_10_gram6_run0_eq

def box22604_10_gram6 : Tree 12 := .close 14 0x85a6a895a893a362853282969586a386a26598636532639098309530
private theorem box22604_10_gram6_checked : box22604_10_gram6.checkToFrom row22604Orientation.signs (fun _ => false) box22604_10_gram5_left = true :=
  Tree.checkToFrom_close_eq box22604_10_gram6_run (by decide +kernel)

private def box22604_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_10_gram5_right.bind (run row22604Orientation.signs 32 0x85bab5a9a986958698a5b9749764b983b573b482b382b53285327532b432846197417321a890649082969586a0957194976473648193b273b382a0528432423140317321649043909830b2879586a286a26571949764736465828032403187216490439095108296958671949764819398634391409164906390983092309130))).map Grid.toRows)
private def box22604_10_gram7_run0 : Option (Grid 12) := box22604_10_gram7_run0Rows.map Grid.ofRows
private theorem box22604_10_gram7_run0_eq : (box22604_10_gram5_right.bind (run row22604Orientation.signs 32 0x85bab5a9a986958698a5b9749764b983b573b482b382b53285327532b432846197417321a890649082969586a0957194976473648193b273b382a0528432423140317321649043909830b2879586a286a26571949764736465828032403187216490439095108296958671949764819398634391409164906390983092309130)) = box22604_10_gram7_run0 := by decide +kernel

private def box22604_10_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_10_gram7_run0.bind (run row22604Orientation.signs 32 0x85bab5a9a986958698a5b9749764b983b573b482b382b53285327532b432846197417321a890649082969586a0957194976473648193b273b382a05284324231))).map Grid.toRows)
private def box22604_10_gram7_run32 : Option (Grid 12) := box22604_10_gram7_run32Rows.map Grid.ofRows
private theorem box22604_10_gram7_run32_eq : (box22604_10_gram7_run0.bind (run row22604Orientation.signs 32 0x85bab5a9a986958698a5b9749764b983b573b482b382b53285327532b432846197417321a890649082969586a0957194976473648193b273b382a05284324231)) = box22604_10_gram7_run32 := by decide +kernel

private theorem box22604_10_gram7_run : box22604_10_gram5_right.bind (run row22604Orientation.signs 64 0x85bab5a9a986958698a5b9749764b983b573b482b382b53285327532b432846197417321a890649082969586a0957194976473648193b273b382a0528432423140317321649043909830b2879586a286a26571949764736465828032403187216490439095108296958671949764819398634391409164906390983092309130) = box22604_10_gram7_run32 :=
  run_from_eq row22604Orientation.signs 32 32 0x85bab5a9a986958698a5b9749764b983b573b482b382b53285327532b432846197417321a890649082969586a0957194976473648193b273b382a0528432423140317321649043909830b2879586a286a26571949764736465828032403187216490439095108296958671949764819398634391409164906390983092309130 box22604_10_gram7_run0_eq (box22604_10_gram7_run32_eq)

def box22604_10_gram7 : Tree 12 := .close 64 0x85bab5a9a986958698a5b9749764b983b573b482b382b53285327532b432846197417321a890649082969586a0957194976473648193b273b382a0528432423140317321649043909830b2879586a286a26571949764736465828032403187216490439095108296958671949764819398634391409164906390983092309130
private theorem box22604_10_gram7_checked : box22604_10_gram7.checkToFrom row22604Orientation.signs (fun _ => false) box22604_10_gram5_right = true :=
  Tree.checkToFrom_close_eq box22604_10_gram7_run (by decide +kernel)

def box22604_10_gram5 : Tree 12 := .split 23 0x80328296403198309283658243628532803242314390916082966190918098309863635261528032502192302130 0 9 (30315294454256) box22604_10_gram6 box22604_10_gram7
private theorem box22604_10_gram5_checked : box22604_10_gram5.checkToFrom row22604Orientation.signs (fun _ => false) box22604_10_gram4_left = true :=
  Tree.checkToFrom_split_eq box22604_10_gram5_run box22604_10_gram5_left_eq box22604_10_gram5_right_eq box22604_10_gram6_checked box22604_10_gram7_checked

private def box22604_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_10_gram4_right.bind (run row22604Orientation.signs 4 0x3251213032512130))).map Grid.toRows)
private def box22604_10_gram8_run0 : Option (Grid 12) := box22604_10_gram8_run0Rows.map Grid.ofRows
private theorem box22604_10_gram8_run0_eq : (box22604_10_gram4_right.bind (run row22604Orientation.signs 4 0x3251213032512130)) = box22604_10_gram8_run0 := by decide +kernel

private theorem box22604_10_gram8_run : box22604_10_gram4_right.bind (run row22604Orientation.signs 4 0x3251213032512130) = box22604_10_gram8_run0 :=
  box22604_10_gram8_run0_eq

def box22604_10_gram8 : Tree 12 := .close 4 0x3251213032512130
private theorem box22604_10_gram8_checked : box22604_10_gram8.checkToFrom row22604Orientation.signs (fun _ => false) box22604_10_gram4_right = true :=
  Tree.checkToFrom_close_eq box22604_10_gram8_run (by decide +kernel)

def box22604_10_gram4 : Tree 12 := .split 5 0x65406194649063909130 2 3 (30725736355661) box22604_10_gram5 box22604_10_gram8
private theorem box22604_10_gram4_checked : box22604_10_gram4.checkToFrom row22604Orientation.signs (fun _ => false) box22604_10_gram3_left = true :=
  Tree.checkToFrom_split_eq box22604_10_gram4_run box22604_10_gram4_left_eq box22604_10_gram4_right_eq box22604_10_gram5_checked box22604_10_gram8_checked

private def box22604_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_10_gram3_right.bind (run row22604Orientation.signs 4 0x6540976464906390))).map Grid.toRows)
private def box22604_10_gram9_run0 : Option (Grid 12) := box22604_10_gram9_run0Rows.map Grid.ofRows
private theorem box22604_10_gram9_run0_eq : (box22604_10_gram3_right.bind (run row22604Orientation.signs 4 0x6540976464906390)) = box22604_10_gram9_run0 := by decide +kernel

private theorem box22604_10_gram9_run : box22604_10_gram3_right.bind (run row22604Orientation.signs 4 0x6540976464906390) = box22604_10_gram9_run0 :=
  box22604_10_gram9_run0_eq

private def box22604_10_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_10_gram9_run0 0 0 2 3 (30725736355661) false).map Grid.toRows)
private def box22604_10_gram9_left : Option (Grid 12) := box22604_10_gram9_leftRows.map Grid.ofRows
private theorem box22604_10_gram9_left_eq : splitChild? row22604Orientation.signs box22604_10_gram9_run0 0 0 2 3 (30725736355661) false = box22604_10_gram9_left := by decide +kernel

private def box22604_10_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_10_gram9_run0 0 0 2 3 (30725736355661) true).map Grid.toRows)
private def box22604_10_gram9_right : Option (Grid 12) := box22604_10_gram9_rightRows.map Grid.ofRows
private theorem box22604_10_gram9_right_eq : splitChild? row22604Orientation.signs box22604_10_gram9_run0 0 0 2 3 (30725736355661) true = box22604_10_gram9_right := by decide +kernel

private def box22604_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_10_gram9_left.bind (run row22604Orientation.signs 19 0x4031439040314390a275753273217194439191309180b1759863635285328132803250212130))).map Grid.toRows)
private def box22604_10_gram10_run0 : Option (Grid 12) := box22604_10_gram10_run0Rows.map Grid.ofRows
private theorem box22604_10_gram10_run0_eq : (box22604_10_gram9_left.bind (run row22604Orientation.signs 19 0x4031439040314390a275753273217194439191309180b1759863635285328132803250212130)) = box22604_10_gram10_run0 := by decide +kernel

private theorem box22604_10_gram10_run : box22604_10_gram9_left.bind (run row22604Orientation.signs 19 0x4031439040314390a275753273217194439191309180b1759863635285328132803250212130) = box22604_10_gram10_run0 :=
  box22604_10_gram10_run0_eq

private def box22604_10_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_10_gram10_run0 0 0 0 9 (42134445634268) false).map Grid.toRows)
private def box22604_10_gram10_left : Option (Grid 12) := box22604_10_gram10_leftRows.map Grid.ofRows
private theorem box22604_10_gram10_left_eq : splitChild? row22604Orientation.signs box22604_10_gram10_run0 0 0 0 9 (42134445634268) false = box22604_10_gram10_left := by decide +kernel

private def box22604_10_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_10_gram10_run0 0 0 0 9 (42134445634268) true).map Grid.toRows)
private def box22604_10_gram10_right : Option (Grid 12) := box22604_10_gram10_rightRows.map Grid.ofRows
private theorem box22604_10_gram10_right_eq : splitChild? row22604Orientation.signs box22604_10_gram10_run0 0 0 0 9 (42134445634268) true = box22604_10_gram10_right := by decide +kernel

private def box22604_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_10_gram10_left.bind (run row22604Orientation.signs 32 0x8296b182b13254719830b28771949764b38280324031872164904390b28782967194403187219830803297419541829671949764819361939863649063904390983092309130))).map Grid.toRows)
private def box22604_10_gram11_run0 : Option (Grid 12) := box22604_10_gram11_run0Rows.map Grid.ofRows
private theorem box22604_10_gram11_run0_eq : (box22604_10_gram10_left.bind (run row22604Orientation.signs 32 0x8296b182b13254719830b28771949764b38280324031872164904390b28782967194403187219830803297419541829671949764819361939863649063904390983092309130)) = box22604_10_gram11_run0 := by decide +kernel

private def box22604_10_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_10_gram11_run0.bind (run row22604Orientation.signs 3 0x8296b182b132))).map Grid.toRows)
private def box22604_10_gram11_run32 : Option (Grid 12) := box22604_10_gram11_run32Rows.map Grid.ofRows
private theorem box22604_10_gram11_run32_eq : (box22604_10_gram11_run0.bind (run row22604Orientation.signs 3 0x8296b182b132)) = box22604_10_gram11_run32 := by decide +kernel

private theorem box22604_10_gram11_run : box22604_10_gram10_left.bind (run row22604Orientation.signs 35 0x8296b182b13254719830b28771949764b38280324031872164904390b28782967194403187219830803297419541829671949764819361939863649063904390983092309130) = box22604_10_gram11_run32 :=
  run_from_eq row22604Orientation.signs 32 3 0x8296b182b13254719830b28771949764b38280324031872164904390b28782967194403187219830803297419541829671949764819361939863649063904390983092309130 box22604_10_gram11_run0_eq (box22604_10_gram11_run32_eq)

private def box22604_10_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_10_gram11_run32 0 0 2 3 (27565727609955) false).map Grid.toRows)
private def box22604_10_gram11_left : Option (Grid 12) := box22604_10_gram11_leftRows.map Grid.ofRows
private theorem box22604_10_gram11_left_eq : splitChild? row22604Orientation.signs box22604_10_gram11_run32 0 0 2 3 (27565727609955) false = box22604_10_gram11_left := by decide +kernel

private def box22604_10_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_10_gram11_run32 0 0 2 3 (27565727609955) true).map Grid.toRows)
private def box22604_10_gram11_right : Option (Grid 12) := box22604_10_gram11_rightRows.map Grid.ofRows
private theorem box22604_10_gram11_right_eq : splitChild? row22604Orientation.signs box22604_10_gram11_run32 0 0 2 3 (27565727609955) true = box22604_10_gram11_right := by decide +kernel

private def box22604_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_10_gram11_left.bind (run row22604Orientation.signs 32 0xa185a17571949764a7b3a193b382a832a732853281327621732185a68296a386a39571949764a893b273b382a35295415341543176216521732143909830b287a2968296a386a2757194976461939562a3626352873275328032403187217621732164904390654092302130))).map Grid.toRows)
private def box22604_10_gram12_run0 : Option (Grid 12) := box22604_10_gram12_run0Rows.map Grid.ofRows
private theorem box22604_10_gram12_run0_eq : (box22604_10_gram11_left.bind (run row22604Orientation.signs 32 0xa185a17571949764a7b3a193b382a832a732853281327621732185a68296a386a39571949764a893b273b382a35295415341543176216521732143909830b287a2968296a386a2757194976461939562a3626352873275328032403187217621732164904390654092302130)) = box22604_10_gram12_run0 := by decide +kernel

private def box22604_10_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_10_gram12_run0.bind (run row22604Orientation.signs 22 0xa185a17571949764a7b3a193b382a832a732853281327621732185a68296a386a39571949764a893b273b382))).map Grid.toRows)
private def box22604_10_gram12_run32 : Option (Grid 12) := box22604_10_gram12_run32Rows.map Grid.ofRows
private theorem box22604_10_gram12_run32_eq : (box22604_10_gram12_run0.bind (run row22604Orientation.signs 22 0xa185a17571949764a7b3a193b382a832a732853281327621732185a68296a386a39571949764a893b273b382)) = box22604_10_gram12_run32 := by decide +kernel

private theorem box22604_10_gram12_run : box22604_10_gram11_left.bind (run row22604Orientation.signs 54 0xa185a17571949764a7b3a193b382a832a732853281327621732185a68296a386a39571949764a893b273b382a35295415341543176216521732143909830b287a2968296a386a2757194976461939562a3626352873275328032403187217621732164904390654092302130) = box22604_10_gram12_run32 :=
  run_from_eq row22604Orientation.signs 32 22 0xa185a17571949764a7b3a193b382a832a732853281327621732185a68296a386a39571949764a893b273b382a35295415341543176216521732143909830b287a2968296a386a2757194976461939562a3626352873275328032403187217621732164904390654092302130 box22604_10_gram12_run0_eq (box22604_10_gram12_run32_eq)

def box22604_10_gram12 : Tree 12 := .close 54 0xa185a17571949764a7b3a193b382a832a732853281327621732185a68296a386a39571949764a893b273b382a35295415341543176216521732143909830b287a2968296a386a2757194976461939562a3626352873275328032403187217621732164904390654092302130
private theorem box22604_10_gram12_checked : box22604_10_gram12.checkToFrom row22604Orientation.signs (fun _ => false) box22604_10_gram11_left = true :=
  Tree.checkToFrom_close_eq box22604_10_gram12_run (by decide +kernel)

private def box22604_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_10_gram11_right.bind (run row22604Orientation.signs 29 0xb2a3b273a253b382a382a352a890a2968296a295a095a275b2739863b3829562a3626352983275328032b2719531923173215321502192302130))).map Grid.toRows)
private def box22604_10_gram13_run0 : Option (Grid 12) := box22604_10_gram13_run0Rows.map Grid.ofRows
private theorem box22604_10_gram13_run0_eq : (box22604_10_gram11_right.bind (run row22604Orientation.signs 29 0xb2a3b273a253b382a382a352a890a2968296a295a095a275b2739863b3829562a3626352983275328032b2719531923173215321502192302130)) = box22604_10_gram13_run0 := by decide +kernel

private theorem box22604_10_gram13_run : box22604_10_gram11_right.bind (run row22604Orientation.signs 29 0xb2a3b273a253b382a382a352a890a2968296a295a095a275b2739863b3829562a3626352983275328032b2719531923173215321502192302130) = box22604_10_gram13_run0 :=
  box22604_10_gram13_run0_eq

def box22604_10_gram13 : Tree 12 := .close 29 0xb2a3b273a253b382a382a352a890a2968296a295a095a275b2739863b3829562a3626352983275328032b2719531923173215321502192302130
private theorem box22604_10_gram13_checked : box22604_10_gram13.checkToFrom row22604Orientation.signs (fun _ => false) box22604_10_gram11_right = true :=
  Tree.checkToFrom_close_eq box22604_10_gram13_run (by decide +kernel)

def box22604_10_gram11 : Tree 12 := .split 35 0x8296b182b13254719830b28771949764b38280324031872164904390b28782967194403187219830803297419541829671949764819361939863649063904390983092309130 2 3 (27565727609955) box22604_10_gram12 box22604_10_gram13
private theorem box22604_10_gram11_checked : box22604_10_gram11.checkToFrom row22604Orientation.signs (fun _ => false) box22604_10_gram10_left = true :=
  Tree.checkToFrom_split_eq box22604_10_gram11_run box22604_10_gram11_left_eq box22604_10_gram11_right_eq box22604_10_gram12_checked box22604_10_gram13_checked

private def box22604_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_10_gram10_right.bind (run row22604Orientation.signs 32 0x312021a6a2853285a1858193a853985382535382a8328532a25185a68296a386a18698a5a395a35295415431a8904390a360654085a6a095a8b2a0525471954154314031649043906540a2967194976461939863547197419231403164906390439092309130))).map Grid.toRows)
private def box22604_10_gram14_run0 : Option (Grid 12) := box22604_10_gram14_run0Rows.map Grid.ofRows
private theorem box22604_10_gram14_run0_eq : (box22604_10_gram10_right.bind (run row22604Orientation.signs 32 0x312021a6a2853285a1858193a853985382535382a8328532a25185a68296a386a18698a5a395a35295415431a8904390a360654085a6a095a8b2a0525471954154314031649043906540a2967194976461939863547197419231403164906390439092309130)) = box22604_10_gram14_run0 := by decide +kernel

private def box22604_10_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_10_gram14_run0.bind (run row22604Orientation.signs 19 0x312021a6a2853285a1858193a853985382535382a8328532a25185a68296a386a18698a5a395))).map Grid.toRows)
private def box22604_10_gram14_run32 : Option (Grid 12) := box22604_10_gram14_run32Rows.map Grid.ofRows
private theorem box22604_10_gram14_run32_eq : (box22604_10_gram14_run0.bind (run row22604Orientation.signs 19 0x312021a6a2853285a1858193a853985382535382a8328532a25185a68296a386a18698a5a395)) = box22604_10_gram14_run32 := by decide +kernel

private theorem box22604_10_gram14_run : box22604_10_gram10_right.bind (run row22604Orientation.signs 51 0x312021a6a2853285a1858193a853985382535382a8328532a25185a68296a386a18698a5a395a35295415431a8904390a360654085a6a095a8b2a0525471954154314031649043906540a2967194976461939863547197419231403164906390439092309130) = box22604_10_gram14_run32 :=
  run_from_eq row22604Orientation.signs 32 19 0x312021a6a2853285a1858193a853985382535382a8328532a25185a68296a386a18698a5a395a35295415431a8904390a360654085a6a095a8b2a0525471954154314031649043906540a2967194976461939863547197419231403164906390439092309130 box22604_10_gram14_run0_eq (box22604_10_gram14_run32_eq)

def box22604_10_gram14 : Tree 12 := .close 51 0x312021a6a2853285a1858193a853985382535382a8328532a25185a68296a386a18698a5a395a35295415431a8904390a360654085a6a095a8b2a0525471954154314031649043906540a2967194976461939863547197419231403164906390439092309130
private theorem box22604_10_gram14_checked : box22604_10_gram14.checkToFrom row22604Orientation.signs (fun _ => false) box22604_10_gram10_right = true :=
  Tree.checkToFrom_close_eq box22604_10_gram14_run (by decide +kernel)

def box22604_10_gram10 : Tree 12 := .split 19 0x4031439040314390a275753273217194439191309180b1759863635285328132803250212130 0 9 (42134445634268) box22604_10_gram11 box22604_10_gram14
private theorem box22604_10_gram10_checked : box22604_10_gram10.checkToFrom row22604Orientation.signs (fun _ => false) box22604_10_gram9_left = true :=
  Tree.checkToFrom_split_eq box22604_10_gram10_run box22604_10_gram10_left_eq box22604_10_gram10_right_eq box22604_10_gram11_checked box22604_10_gram14_checked

private def box22604_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_10_gram9_right.bind (run row22604Orientation.signs 4 0x3251213032512130))).map Grid.toRows)
private def box22604_10_gram15_run0 : Option (Grid 12) := box22604_10_gram15_run0Rows.map Grid.ofRows
private theorem box22604_10_gram15_run0_eq : (box22604_10_gram9_right.bind (run row22604Orientation.signs 4 0x3251213032512130)) = box22604_10_gram15_run0 := by decide +kernel

private theorem box22604_10_gram15_run : box22604_10_gram9_right.bind (run row22604Orientation.signs 4 0x3251213032512130) = box22604_10_gram15_run0 :=
  box22604_10_gram15_run0_eq

def box22604_10_gram15 : Tree 12 := .close 4 0x3251213032512130
private theorem box22604_10_gram15_checked : box22604_10_gram15.checkToFrom row22604Orientation.signs (fun _ => false) box22604_10_gram9_right = true :=
  Tree.checkToFrom_close_eq box22604_10_gram15_run (by decide +kernel)

def box22604_10_gram9 : Tree 12 := .split 4 0x6540976464906390 2 3 (30725736355661) box22604_10_gram10 box22604_10_gram15
private theorem box22604_10_gram9_checked : box22604_10_gram9.checkToFrom row22604Orientation.signs (fun _ => false) box22604_10_gram3_right = true :=
  Tree.checkToFrom_split_eq box22604_10_gram9_run box22604_10_gram9_left_eq box22604_10_gram9_right_eq box22604_10_gram10_checked box22604_10_gram15_checked

def box22604_10_gram3 : Tree 12 := .split 2 0x50212130 0 9 (36224870044262) box22604_10_gram4 box22604_10_gram9
private theorem box22604_10_gram3_checked : box22604_10_gram3.checkToFrom row22604Orientation.signs (fun _ => false) box22604_10_gram2_left = true :=
  Tree.checkToFrom_split_eq box22604_10_gram3_run box22604_10_gram3_left_eq box22604_10_gram3_right_eq box22604_10_gram4_checked box22604_10_gram9_checked

private def box22604_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_10_gram2_right.bind (run row22604Orientation.signs 2 0x50212130))).map Grid.toRows)
private def box22604_10_gram16_run0 : Option (Grid 12) := box22604_10_gram16_run0Rows.map Grid.ofRows
private theorem box22604_10_gram16_run0_eq : (box22604_10_gram2_right.bind (run row22604Orientation.signs 2 0x50212130)) = box22604_10_gram16_run0 := by decide +kernel

private theorem box22604_10_gram16_run : box22604_10_gram2_right.bind (run row22604Orientation.signs 2 0x50212130) = box22604_10_gram16_run0 :=
  box22604_10_gram16_run0_eq

def box22604_10_gram16 : Tree 12 := .close 2 0x50212130
private theorem box22604_10_gram16_checked : box22604_10_gram16.checkToFrom row22604Orientation.signs (fun _ => false) box22604_10_gram2_right = true :=
  Tree.checkToFrom_close_eq box22604_10_gram16_run (by decide +kernel)

def box22604_10_gram2 : Tree 12 := .split 2 0x84966490 2 3 (37045753847073) box22604_10_gram3 box22604_10_gram16
private theorem box22604_10_gram2_checked : box22604_10_gram2.checkToFrom row22604Orientation.signs (fun _ => false) box22604_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box22604_10_gram2_run box22604_10_gram2_left_eq box22604_10_gram2_right_eq box22604_10_gram3_checked box22604_10_gram16_checked

private def box22604_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_10_gram1_right.bind (run row22604Orientation.signs 6 0x719443919130976464909140))).map Grid.toRows)
private def box22604_10_gram17_run0 : Option (Grid 12) := box22604_10_gram17_run0Rows.map Grid.ofRows
private theorem box22604_10_gram17_run0_eq : (box22604_10_gram1_right.bind (run row22604Orientation.signs 6 0x719443919130976464909140)) = box22604_10_gram17_run0 := by decide +kernel

private theorem box22604_10_gram17_run : box22604_10_gram1_right.bind (run row22604Orientation.signs 6 0x719443919130976464909140) = box22604_10_gram17_run0 :=
  box22604_10_gram17_run0_eq

private def box22604_10_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_10_gram17_run0 0 0 2 3 (37045753847073) false).map Grid.toRows)
private def box22604_10_gram17_left : Option (Grid 12) := box22604_10_gram17_leftRows.map Grid.ofRows
private theorem box22604_10_gram17_left_eq : splitChild? row22604Orientation.signs box22604_10_gram17_run0 0 0 2 3 (37045753847073) false = box22604_10_gram17_left := by decide +kernel

private def box22604_10_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_10_gram17_run0 0 0 2 3 (37045753847073) true).map Grid.toRows)
private def box22604_10_gram17_right : Option (Grid 12) := box22604_10_gram17_rightRows.map Grid.ofRows
private theorem box22604_10_gram17_right_eq : splitChild? row22604Orientation.signs box22604_10_gram17_run0 0 0 2 3 (37045753847073) true = box22604_10_gram17_right := by decide +kernel

private def box22604_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_10_gram17_left.bind (run row22604Orientation.signs 3 0x853280322130))).map Grid.toRows)
private def box22604_10_gram18_run0 : Option (Grid 12) := box22604_10_gram18_run0Rows.map Grid.ofRows
private theorem box22604_10_gram18_run0_eq : (box22604_10_gram17_left.bind (run row22604Orientation.signs 3 0x853280322130)) = box22604_10_gram18_run0 := by decide +kernel

private theorem box22604_10_gram18_run : box22604_10_gram17_left.bind (run row22604Orientation.signs 3 0x853280322130) = box22604_10_gram18_run0 :=
  box22604_10_gram18_run0_eq

private def box22604_10_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_10_gram18_run0 0 0 0 9 (59863172404287) false).map Grid.toRows)
private def box22604_10_gram18_left : Option (Grid 12) := box22604_10_gram18_leftRows.map Grid.ofRows
private theorem box22604_10_gram18_left_eq : splitChild? row22604Orientation.signs box22604_10_gram18_run0 0 0 0 9 (59863172404287) false = box22604_10_gram18_left := by decide +kernel

private def box22604_10_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_10_gram18_run0 0 0 0 9 (59863172404287) true).map Grid.toRows)
private def box22604_10_gram18_right : Option (Grid 12) := box22604_10_gram18_rightRows.map Grid.ofRows
private theorem box22604_10_gram18_right_eq : splitChild? row22604Orientation.signs box22604_10_gram18_run0 0 0 0 9 (59863172404287) true = box22604_10_gram18_right := by decide +kernel

private def box22604_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_10_gram18_left.bind (run row22604Orientation.signs 9 0x547195414031719497646490639043909130))).map Grid.toRows)
private def box22604_10_gram19_run0 : Option (Grid 12) := box22604_10_gram19_run0Rows.map Grid.ofRows
private theorem box22604_10_gram19_run0_eq : (box22604_10_gram18_left.bind (run row22604Orientation.signs 9 0x547195414031719497646490639043909130)) = box22604_10_gram19_run0 := by decide +kernel

private theorem box22604_10_gram19_run : box22604_10_gram18_left.bind (run row22604Orientation.signs 9 0x547195414031719497646490639043909130) = box22604_10_gram19_run0 :=
  box22604_10_gram19_run0_eq

private def box22604_10_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_10_gram19_run0 0 0 2 3 (30725736355661) false).map Grid.toRows)
private def box22604_10_gram19_left : Option (Grid 12) := box22604_10_gram19_leftRows.map Grid.ofRows
private theorem box22604_10_gram19_left_eq : splitChild? row22604Orientation.signs box22604_10_gram19_run0 0 0 2 3 (30725736355661) false = box22604_10_gram19_left := by decide +kernel

private def box22604_10_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22604Orientation.signs box22604_10_gram19_run0 0 0 2 3 (30725736355661) true).map Grid.toRows)
private def box22604_10_gram19_right : Option (Grid 12) := box22604_10_gram19_rightRows.map Grid.ofRows
private theorem box22604_10_gram19_right_eq : splitChild? row22604Orientation.signs box22604_10_gram19_run0 0 0 2 3 (30725736355661) true = box22604_10_gram19_right := by decide +kernel

private def box22604_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_10_gram19_left.bind (run row22604Orientation.signs 29 0xa953a382a3629531a285a2538253538285a6a386a8906540a095a05295319540a296a27563529832753273415341543150214390654092302130))).map Grid.toRows)
private def box22604_10_gram20_run0 : Option (Grid 12) := box22604_10_gram20_run0Rows.map Grid.ofRows
private theorem box22604_10_gram20_run0_eq : (box22604_10_gram19_left.bind (run row22604Orientation.signs 29 0xa953a382a3629531a285a2538253538285a6a386a8906540a095a05295319540a296a27563529832753273415341543150214390654092302130)) = box22604_10_gram20_run0 := by decide +kernel

private theorem box22604_10_gram20_run : box22604_10_gram19_left.bind (run row22604Orientation.signs 29 0xa953a382a3629531a285a2538253538285a6a386a8906540a095a05295319540a296a27563529832753273415341543150214390654092302130) = box22604_10_gram20_run0 :=
  box22604_10_gram20_run0_eq

def box22604_10_gram20 : Tree 12 := .close 29 0xa953a382a3629531a285a2538253538285a6a386a8906540a095a05295319540a296a27563529832753273415341543150214390654092302130
private theorem box22604_10_gram20_checked : box22604_10_gram20.checkToFrom row22604Orientation.signs (fun _ => false) box22604_10_gram19_left = true :=
  Tree.checkToFrom_close_eq box22604_10_gram20_run (by decide +kernel)

private def box22604_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_10_gram19_right.bind (run row22604Orientation.signs 4 0x3251213032512130))).map Grid.toRows)
private def box22604_10_gram21_run0 : Option (Grid 12) := box22604_10_gram21_run0Rows.map Grid.ofRows
private theorem box22604_10_gram21_run0_eq : (box22604_10_gram19_right.bind (run row22604Orientation.signs 4 0x3251213032512130)) = box22604_10_gram21_run0 := by decide +kernel

private theorem box22604_10_gram21_run : box22604_10_gram19_right.bind (run row22604Orientation.signs 4 0x3251213032512130) = box22604_10_gram21_run0 :=
  box22604_10_gram21_run0_eq

def box22604_10_gram21 : Tree 12 := .close 4 0x3251213032512130
private theorem box22604_10_gram21_checked : box22604_10_gram21.checkToFrom row22604Orientation.signs (fun _ => false) box22604_10_gram19_right = true :=
  Tree.checkToFrom_close_eq box22604_10_gram21_run (by decide +kernel)

def box22604_10_gram19 : Tree 12 := .split 9 0x547195414031719497646490639043909130 2 3 (30725736355661) box22604_10_gram20 box22604_10_gram21
private theorem box22604_10_gram19_checked : box22604_10_gram19.checkToFrom row22604Orientation.signs (fun _ => false) box22604_10_gram18_left = true :=
  Tree.checkToFrom_split_eq box22604_10_gram19_run box22604_10_gram19_left_eq box22604_10_gram19_right_eq box22604_10_gram20_checked box22604_10_gram21_checked

private def box22604_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_10_gram18_right.bind (run row22604Orientation.signs 32 0xa283a2538253a832534185a6a386a395a3526352a890a3606540a0956352a0525471954153415431403150216540a296a096a275719497532153753243919541734154316390439092309130))).map Grid.toRows)
private def box22604_10_gram22_run0 : Option (Grid 12) := box22604_10_gram22_run0Rows.map Grid.ofRows
private theorem box22604_10_gram22_run0_eq : (box22604_10_gram18_right.bind (run row22604Orientation.signs 32 0xa283a2538253a832534185a6a386a395a3526352a890a3606540a0956352a0525471954153415431403150216540a296a096a275719497532153753243919541734154316390439092309130)) = box22604_10_gram22_run0 := by decide +kernel

private def box22604_10_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_10_gram22_run0.bind (run row22604Orientation.signs 6 0xa283a2538253a832534185a6))).map Grid.toRows)
private def box22604_10_gram22_run32 : Option (Grid 12) := box22604_10_gram22_run32Rows.map Grid.ofRows
private theorem box22604_10_gram22_run32_eq : (box22604_10_gram22_run0.bind (run row22604Orientation.signs 6 0xa283a2538253a832534185a6)) = box22604_10_gram22_run32 := by decide +kernel

private theorem box22604_10_gram22_run : box22604_10_gram18_right.bind (run row22604Orientation.signs 38 0xa283a2538253a832534185a6a386a395a3526352a890a3606540a0956352a0525471954153415431403150216540a296a096a275719497532153753243919541734154316390439092309130) = box22604_10_gram22_run32 :=
  run_from_eq row22604Orientation.signs 32 6 0xa283a2538253a832534185a6a386a395a3526352a890a3606540a0956352a0525471954153415431403150216540a296a096a275719497532153753243919541734154316390439092309130 box22604_10_gram22_run0_eq (box22604_10_gram22_run32_eq)

def box22604_10_gram22 : Tree 12 := .close 38 0xa283a2538253a832534185a6a386a395a3526352a890a3606540a0956352a0525471954153415431403150216540a296a096a275719497532153753243919541734154316390439092309130
private theorem box22604_10_gram22_checked : box22604_10_gram22.checkToFrom row22604Orientation.signs (fun _ => false) box22604_10_gram18_right = true :=
  Tree.checkToFrom_close_eq box22604_10_gram22_run (by decide +kernel)

def box22604_10_gram18 : Tree 12 := .split 3 0x853280322130 0 9 (59863172404287) box22604_10_gram19 box22604_10_gram22
private theorem box22604_10_gram18_checked : box22604_10_gram18.checkToFrom row22604Orientation.signs (fun _ => false) box22604_10_gram17_left = true :=
  Tree.checkToFrom_split_eq box22604_10_gram18_run box22604_10_gram18_left_eq box22604_10_gram18_right_eq box22604_10_gram19_checked box22604_10_gram22_checked

private def box22604_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_10_gram17_right.bind (run row22604Orientation.signs 2 0x50212130))).map Grid.toRows)
private def box22604_10_gram23_run0 : Option (Grid 12) := box22604_10_gram23_run0Rows.map Grid.ofRows
private theorem box22604_10_gram23_run0_eq : (box22604_10_gram17_right.bind (run row22604Orientation.signs 2 0x50212130)) = box22604_10_gram23_run0 := by decide +kernel

private theorem box22604_10_gram23_run : box22604_10_gram17_right.bind (run row22604Orientation.signs 2 0x50212130) = box22604_10_gram23_run0 :=
  box22604_10_gram23_run0_eq

def box22604_10_gram23 : Tree 12 := .close 2 0x50212130
private theorem box22604_10_gram23_checked : box22604_10_gram23.checkToFrom row22604Orientation.signs (fun _ => false) box22604_10_gram17_right = true :=
  Tree.checkToFrom_close_eq box22604_10_gram23_run (by decide +kernel)

def box22604_10_gram17 : Tree 12 := .split 6 0x719443919130976464909140 2 3 (37045753847073) box22604_10_gram18 box22604_10_gram23
private theorem box22604_10_gram17_checked : box22604_10_gram17.checkToFrom row22604Orientation.signs (fun _ => false) box22604_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box22604_10_gram17_run box22604_10_gram17_left_eq box22604_10_gram17_right_eq box22604_10_gram18_checked box22604_10_gram23_checked

def box22604_10_gram1 : Tree 12 := .split 0 0x0 0 9 (48044021224275) box22604_10_gram2 box22604_10_gram17
private theorem box22604_10_gram1_checked : box22604_10_gram1.checkToFrom row22604Orientation.signs (fun _ => false) box22604_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box22604_10_gram1_run box22604_10_gram1_left_eq box22604_10_gram1_right_eq box22604_10_gram2_checked box22604_10_gram17_checked

private def box22604_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22604_10_gram0_right.bind (run row22604Orientation.signs 1 0x3120))).map Grid.toRows)
private def box22604_10_gram24_run0 : Option (Grid 12) := box22604_10_gram24_run0Rows.map Grid.ofRows
private theorem box22604_10_gram24_run0_eq : (box22604_10_gram0_right.bind (run row22604Orientation.signs 1 0x3120)) = box22604_10_gram24_run0 := by decide +kernel

private theorem box22604_10_gram24_run : box22604_10_gram0_right.bind (run row22604Orientation.signs 1 0x3120) = box22604_10_gram24_run0 :=
  box22604_10_gram24_run0_eq

def box22604_10_gram24 : Tree 12 := .close 1 0x3120
private theorem box22604_10_gram24_checked : box22604_10_gram24.checkToFrom row22604Orientation.signs (fun _ => false) box22604_10_gram0_right = true :=
  Tree.checkToFrom_close_eq box22604_10_gram24_run (by decide +kernel)

def box22604_10_gram0 : Tree 12 := .split 10 0x2153547132107154215373827351853132802130 2 3 (49685788829896) box22604_10_gram1 box22604_10_gram24
private theorem box22604_10_gram0_checked : box22604_10_gram0.checkToFrom row22604Orientation.signs (fun _ => false) box22604_10_start = true :=
  Tree.checkToFrom_split_eq box22604_10_gram0_run box22604_10_gram0_left_eq box22604_10_gram0_right_eq box22604_10_gram1_checked box22604_10_gram24_checked

def box22604_10 : CoherenceTree 12 := .box box22604_10_gram0

theorem box22604_10_checked : box22604_10.withAngles row22604Pattern row22604Orientation.signs row22604Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22604Pattern) (s := row22604Orientation.signs) (cuts := row22604Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box22604_10_gram0)
    box22604_10_start_eq box22604_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
