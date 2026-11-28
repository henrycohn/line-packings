module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box15.Bounds

/-! # Gram checks for row 27029 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27029_15_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram55_left.bind (run row27029Orientation.signs 8 0xb041b431b45154105431502121b553b1))).map Grid.toRows)
private def box27029_15_gram56_run0 : Option (Grid 12) := box27029_15_gram56_run0Rows.map Grid.ofRows
private theorem box27029_15_gram56_run0_eq : (box27029_15_gram55_left.bind (run row27029Orientation.signs 8 0xb041b431b45154105431502121b553b1)) = box27029_15_gram56_run0 := by decide +kernel

private theorem box27029_15_gram56_run : box27029_15_gram55_left.bind (run row27029Orientation.signs 8 0xb041b431b45154105431502121b553b1) = box27029_15_gram56_run0 :=
  box27029_15_gram56_run0_eq

private def box27029_15_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_15_gram56_run0 0 0 3 11 (-46196566651279) false).map Grid.toRows)
private def box27029_15_gram56_left : Option (Grid 12) := box27029_15_gram56_leftRows.map Grid.ofRows
private theorem box27029_15_gram56_left_eq : splitChild? row27029Orientation.signs box27029_15_gram56_run0 0 0 3 11 (-46196566651279) false = box27029_15_gram56_left := by decide +kernel

private def box27029_15_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_15_gram56_run0 0 0 3 11 (-46196566651279) true).map Grid.toRows)
private def box27029_15_gram56_right : Option (Grid 12) := box27029_15_gram56_rightRows.map Grid.ofRows
private theorem box27029_15_gram56_right_eq : splitChild? row27029Orientation.signs box27029_15_gram56_run0 0 0 3 11 (-46196566651279) true = box27029_15_gram56_right := by decide +kernel

private def box27029_15_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram56_left.bind (run row27029Orientation.signs 4 0x81b3814384b3b431))).map Grid.toRows)
private def box27029_15_gram57_run0 : Option (Grid 12) := box27029_15_gram57_run0Rows.map Grid.ofRows
private theorem box27029_15_gram57_run0_eq : (box27029_15_gram56_left.bind (run row27029Orientation.signs 4 0x81b3814384b3b431)) = box27029_15_gram57_run0 := by decide +kernel

private theorem box27029_15_gram57_run : box27029_15_gram56_left.bind (run row27029Orientation.signs 4 0x81b3814384b3b431) = box27029_15_gram57_run0 :=
  box27029_15_gram57_run0_eq

private def box27029_15_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_15_gram57_run0 0 0 1 11 (99479285666999) false).map Grid.toRows)
private def box27029_15_gram57_left : Option (Grid 12) := box27029_15_gram57_leftRows.map Grid.ofRows
private theorem box27029_15_gram57_left_eq : splitChild? row27029Orientation.signs box27029_15_gram57_run0 0 0 1 11 (99479285666999) false = box27029_15_gram57_left := by decide +kernel

private def box27029_15_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_15_gram57_run0 0 0 1 11 (99479285666999) true).map Grid.toRows)
private def box27029_15_gram57_right : Option (Grid 12) := box27029_15_gram57_rightRows.map Grid.ofRows
private theorem box27029_15_gram57_right_eq : splitChild? row27029Orientation.signs box27029_15_gram57_run0 0 0 1 11 (99479285666999) true = box27029_15_gram57_right := by decide +kernel

private def box27029_15_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram57_left.bind (run row27029Orientation.signs 32 0x953232404230321042a9a4b892b6329593549254b9a395a3a3b1423121b042305410321095baba75a17593b4b953b781b751b251502121b0b210a3b8a3b5a1b571b5ba7593b481b353b150b1b781b751b251b431b031))).map Grid.toRows)
private def box27029_15_gram58_run0 : Option (Grid 12) := box27029_15_gram58_run0Rows.map Grid.ofRows
private theorem box27029_15_gram58_run0_eq : (box27029_15_gram57_left.bind (run row27029Orientation.signs 32 0x953232404230321042a9a4b892b6329593549254b9a395a3a3b1423121b042305410321095baba75a17593b4b953b781b751b251502121b0b210a3b8a3b5a1b571b5ba7593b481b353b150b1b781b751b251b431b031)) = box27029_15_gram58_run0 := by decide +kernel

private def box27029_15_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram58_run0.bind (run row27029Orientation.signs 11 0x953232404230321042a9a4b892b6329593549254b9a3))).map Grid.toRows)
private def box27029_15_gram58_run32 : Option (Grid 12) := box27029_15_gram58_run32Rows.map Grid.ofRows
private theorem box27029_15_gram58_run32_eq : (box27029_15_gram58_run0.bind (run row27029Orientation.signs 11 0x953232404230321042a9a4b892b6329593549254b9a3)) = box27029_15_gram58_run32 := by decide +kernel

private theorem box27029_15_gram58_run : box27029_15_gram57_left.bind (run row27029Orientation.signs 43 0x953232404230321042a9a4b892b6329593549254b9a395a3a3b1423121b042305410321095baba75a17593b4b953b781b751b251502121b0b210a3b8a3b5a1b571b5ba7593b481b353b150b1b781b751b251b431b031) = box27029_15_gram58_run32 :=
  run_from_eq row27029Orientation.signs 32 11 0x953232404230321042a9a4b892b6329593549254b9a395a3a3b1423121b042305410321095baba75a17593b4b953b781b751b251502121b0b210a3b8a3b5a1b571b5ba7593b481b353b150b1b781b751b251b431b031 box27029_15_gram58_run0_eq (box27029_15_gram58_run32_eq)

def box27029_15_gram58 : Tree 12 := .close 43 0x953232404230321042a9a4b892b6329593549254b9a395a3a3b1423121b042305410321095baba75a17593b4b953b781b751b251502121b0b210a3b8a3b5a1b571b5ba7593b481b353b150b1b781b751b251b431b031
private theorem box27029_15_gram58_checked : box27029_15_gram58.checkToFrom row27029Orientation.signs (fun _ => false) box27029_15_gram57_left = true :=
  Tree.checkToFrom_close_eq box27029_15_gram58_run (by decide +kernel)

private def box27029_15_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram57_right.bind (run row27029Orientation.signs 27 0x93b4321095baa4b8ba75b95385b1b781a3b571b5ba7593b4b9538543b781425121b0b21093b484b354b381b3b253605253b1b431b031))).map Grid.toRows)
private def box27029_15_gram59_run0 : Option (Grid 12) := box27029_15_gram59_run0Rows.map Grid.ofRows
private theorem box27029_15_gram59_run0_eq : (box27029_15_gram57_right.bind (run row27029Orientation.signs 27 0x93b4321095baa4b8ba75b95385b1b781a3b571b5ba7593b4b9538543b781425121b0b21093b484b354b381b3b253605253b1b431b031)) = box27029_15_gram59_run0 := by decide +kernel

private theorem box27029_15_gram59_run : box27029_15_gram57_right.bind (run row27029Orientation.signs 27 0x93b4321095baa4b8ba75b95385b1b781a3b571b5ba7593b4b9538543b781425121b0b21093b484b354b381b3b253605253b1b431b031) = box27029_15_gram59_run0 :=
  box27029_15_gram59_run0_eq

private def box27029_15_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_15_gram59_run0 0 0 3 11 (-54356664000118) false).map Grid.toRows)
private def box27029_15_gram59_left : Option (Grid 12) := box27029_15_gram59_leftRows.map Grid.ofRows
private theorem box27029_15_gram59_left_eq : splitChild? row27029Orientation.signs box27029_15_gram59_run0 0 0 3 11 (-54356664000118) false = box27029_15_gram59_left := by decide +kernel

private def box27029_15_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_15_gram59_run0 0 0 3 11 (-54356664000118) true).map Grid.toRows)
private def box27029_15_gram59_right : Option (Grid 12) := box27029_15_gram59_rightRows.map Grid.ofRows
private theorem box27029_15_gram59_right_eq : splitChild? row27029Orientation.signs box27029_15_gram59_run0 0 0 3 11 (-54356664000118) true = box27029_15_gram59_right := by decide +kernel

private def box27029_15_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram59_left.bind (run row27029Orientation.signs 32 0x30a5a394a094509495a3a0539043906293523210a4b8a3b892b660b4935492549054b9a395a3ba53904342818271a051423121b064a9a4b8a3b871b5b785a875a3b493b4a39485b384b354b381b3b953b25353b150b1b431b031))).map Grid.toRows)
private def box27029_15_gram60_run0 : Option (Grid 12) := box27029_15_gram60_run0Rows.map Grid.ofRows
private theorem box27029_15_gram60_run0_eq : (box27029_15_gram59_left.bind (run row27029Orientation.signs 32 0x30a5a394a094509495a3a0539043906293523210a4b8a3b892b660b4935492549054b9a395a3ba53904342818271a051423121b064a9a4b8a3b871b5b785a875a3b493b4a39485b384b354b381b3b953b25353b150b1b431b031)) = box27029_15_gram60_run0 := by decide +kernel

private def box27029_15_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram60_run0.bind (run row27029Orientation.signs 13 0x30a5a394a094509495a3a0539043906293523210a4b8a3b892b6))).map Grid.toRows)
private def box27029_15_gram60_run32 : Option (Grid 12) := box27029_15_gram60_run32Rows.map Grid.ofRows
private theorem box27029_15_gram60_run32_eq : (box27029_15_gram60_run0.bind (run row27029Orientation.signs 13 0x30a5a394a094509495a3a0539043906293523210a4b8a3b892b6)) = box27029_15_gram60_run32 := by decide +kernel

private theorem box27029_15_gram60_run : box27029_15_gram59_left.bind (run row27029Orientation.signs 45 0x30a5a394a094509495a3a0539043906293523210a4b8a3b892b660b4935492549054b9a395a3ba53904342818271a051423121b064a9a4b8a3b871b5b785a875a3b493b4a39485b384b354b381b3b953b25353b150b1b431b031) = box27029_15_gram60_run32 :=
  run_from_eq row27029Orientation.signs 32 13 0x30a5a394a094509495a3a0539043906293523210a4b8a3b892b660b4935492549054b9a395a3ba53904342818271a051423121b064a9a4b8a3b871b5b785a875a3b493b4a39485b384b354b381b3b953b25353b150b1b431b031 box27029_15_gram60_run0_eq (box27029_15_gram60_run32_eq)

def box27029_15_gram60 : Tree 12 := .close 45 0x30a5a394a094509495a3a0539043906293523210a4b8a3b892b660b4935492549054b9a395a3ba53904342818271a051423121b064a9a4b8a3b871b5b785a875a3b493b4a39485b384b354b381b3b953b25353b150b1b431b031
private theorem box27029_15_gram60_checked : box27029_15_gram60.checkToFrom row27029Orientation.signs (fun _ => false) box27029_15_gram59_left = true :=
  Tree.checkToFrom_close_eq box27029_15_gram60_run (by decide +kernel)

private def box27029_15_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram59_right.bind (run row27029Orientation.signs 25 0x3240321042b942a992b6b29632959254b9a395a3ba53b953423121b0b210a3b8a875a3b493b4a39485b3b95353b1b431b031))).map Grid.toRows)
private def box27029_15_gram61_run0 : Option (Grid 12) := box27029_15_gram61_run0Rows.map Grid.ofRows
private theorem box27029_15_gram61_run0_eq : (box27029_15_gram59_right.bind (run row27029Orientation.signs 25 0x3240321042b942a992b6b29632959254b9a395a3ba53b953423121b0b210a3b8a875a3b493b4a39485b3b95353b1b431b031)) = box27029_15_gram61_run0 := by decide +kernel

private theorem box27029_15_gram61_run : box27029_15_gram59_right.bind (run row27029Orientation.signs 25 0x3240321042b942a992b6b29632959254b9a395a3ba53b953423121b0b210a3b8a875a3b493b4a39485b3b95353b1b431b031) = box27029_15_gram61_run0 :=
  box27029_15_gram61_run0_eq

def box27029_15_gram61 : Tree 12 := .close 25 0x3240321042b942a992b6b29632959254b9a395a3ba53b953423121b0b210a3b8a875a3b493b4a39485b3b95353b1b431b031
private theorem box27029_15_gram61_checked : box27029_15_gram61.checkToFrom row27029Orientation.signs (fun _ => false) box27029_15_gram59_right = true :=
  Tree.checkToFrom_close_eq box27029_15_gram61_run (by decide +kernel)

def box27029_15_gram59 : Tree 12 := .split 27 0x93b4321095baa4b8ba75b95385b1b781a3b571b5ba7593b4b9538543b781425121b0b21093b484b354b381b3b253605253b1b431b031 3 11 (-54356664000118) box27029_15_gram60 box27029_15_gram61
private theorem box27029_15_gram59_checked : box27029_15_gram59.checkToFrom row27029Orientation.signs (fun _ => false) box27029_15_gram57_right = true :=
  Tree.checkToFrom_split_eq box27029_15_gram59_run box27029_15_gram59_left_eq box27029_15_gram59_right_eq box27029_15_gram60_checked box27029_15_gram61_checked

def box27029_15_gram57 : Tree 12 := .split 4 0x81b3814384b3b431 1 11 (99479285666999) box27029_15_gram58 box27029_15_gram59
private theorem box27029_15_gram57_checked : box27029_15_gram57.checkToFrom row27029Orientation.signs (fun _ => false) box27029_15_gram56_left = true :=
  Tree.checkToFrom_split_eq box27029_15_gram57_run box27029_15_gram57_left_eq box27029_15_gram57_right_eq box27029_15_gram58_checked box27029_15_gram59_checked

private def box27029_15_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram56_right.bind (run row27029Orientation.signs 24 0xb25142302130632032102130321065b23280218082b38043b2103210a3b893b463b484b380b3b253605250b1b431b031))).map Grid.toRows)
private def box27029_15_gram62_run0 : Option (Grid 12) := box27029_15_gram62_run0Rows.map Grid.ofRows
private theorem box27029_15_gram62_run0_eq : (box27029_15_gram56_right.bind (run row27029Orientation.signs 24 0xb25142302130632032102130321065b23280218082b38043b2103210a3b893b463b484b380b3b253605250b1b431b031)) = box27029_15_gram62_run0 := by decide +kernel

private theorem box27029_15_gram62_run : box27029_15_gram56_right.bind (run row27029Orientation.signs 24 0xb25142302130632032102130321065b23280218082b38043b2103210a3b893b463b484b380b3b253605250b1b431b031) = box27029_15_gram62_run0 :=
  box27029_15_gram62_run0_eq

private def box27029_15_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_15_gram62_run0 0 0 1 11 (99479285666999) false).map Grid.toRows)
private def box27029_15_gram62_left : Option (Grid 12) := box27029_15_gram62_leftRows.map Grid.ofRows
private theorem box27029_15_gram62_left_eq : splitChild? row27029Orientation.signs box27029_15_gram62_run0 0 0 1 11 (99479285666999) false = box27029_15_gram62_left := by decide +kernel

private def box27029_15_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_15_gram62_run0 0 0 1 11 (99479285666999) true).map Grid.toRows)
private def box27029_15_gram62_right : Option (Grid 12) := box27029_15_gram62_rightRows.map Grid.ofRows
private theorem box27029_15_gram62_right_eq : splitChild? row27029Orientation.signs box27029_15_gram62_run0 0 0 1 11 (99479285666999) true = box27029_15_gram62_right := by decide +kernel

private def box27029_15_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram62_left.bind (run row27029Orientation.signs 32 0x529492b395a3a3727352a3b132b1b251a2514230213054105210321095ba92b6a1b5ba7593b421b3b94353b132b150b1b751b251b431b2314231b031b721b2103210))).map Grid.toRows)
private def box27029_15_gram63_run0 : Option (Grid 12) := box27029_15_gram63_run0Rows.map Grid.ofRows
private theorem box27029_15_gram63_run0_eq : (box27029_15_gram62_left.bind (run row27029Orientation.signs 32 0x529492b395a3a3727352a3b132b1b251a2514230213054105210321095ba92b6a1b5ba7593b421b3b94353b132b150b1b751b251b431b2314231b031b721b2103210)) = box27029_15_gram63_run0 := by decide +kernel

private def box27029_15_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram63_run0.bind (run row27029Orientation.signs 1 0x5294))).map Grid.toRows)
private def box27029_15_gram63_run32 : Option (Grid 12) := box27029_15_gram63_run32Rows.map Grid.ofRows
private theorem box27029_15_gram63_run32_eq : (box27029_15_gram63_run0.bind (run row27029Orientation.signs 1 0x5294)) = box27029_15_gram63_run32 := by decide +kernel

private theorem box27029_15_gram63_run : box27029_15_gram62_left.bind (run row27029Orientation.signs 33 0x529492b395a3a3727352a3b132b1b251a2514230213054105210321095ba92b6a1b5ba7593b421b3b94353b132b150b1b751b251b431b2314231b031b721b2103210) = box27029_15_gram63_run32 :=
  run_from_eq row27029Orientation.signs 32 1 0x529492b395a3a3727352a3b132b1b251a2514230213054105210321095ba92b6a1b5ba7593b421b3b94353b132b150b1b751b251b431b2314231b031b721b2103210 box27029_15_gram63_run0_eq (box27029_15_gram63_run32_eq)

def box27029_15_gram63 : Tree 12 := .close 33 0x529492b395a3a3727352a3b132b1b251a2514230213054105210321095ba92b6a1b5ba7593b421b3b94353b132b150b1b751b251b431b2314231b031b721b2103210
private theorem box27029_15_gram63_checked : box27029_15_gram63.checkToFrom row27029Orientation.signs (fun _ => false) box27029_15_gram62_left = true :=
  Tree.checkToFrom_close_eq box27029_15_gram63_run (by decide +kernel)

private def box27029_15_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram62_right.bind (run row27029Orientation.signs 32 0x42b664b363524231213064a932b8a475a6b365b3a38263528271742121b0a2805410321074b871b5ba7565b382b381436352a3b132b1b251b051a0514231b721502121b0b2105210a3b5a1b5ba7563b465b384b353b150b1b781b431b031b7213210))).map Grid.toRows)
private def box27029_15_gram64_run0 : Option (Grid 12) := box27029_15_gram64_run0Rows.map Grid.ofRows
private theorem box27029_15_gram64_run0_eq : (box27029_15_gram62_right.bind (run row27029Orientation.signs 32 0x42b664b363524231213064a932b8a475a6b365b3a38263528271742121b0a2805410321074b871b5ba7565b382b381436352a3b132b1b251b051a0514231b721502121b0b2105210a3b5a1b5ba7563b465b384b353b150b1b781b431b031b7213210)) = box27029_15_gram64_run0 := by decide +kernel

private def box27029_15_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram64_run0.bind (run row27029Orientation.signs 17 0x42b664b363524231213064a932b8a475a6b365b3a38263528271742121b0a2805410))).map Grid.toRows)
private def box27029_15_gram64_run32 : Option (Grid 12) := box27029_15_gram64_run32Rows.map Grid.ofRows
private theorem box27029_15_gram64_run32_eq : (box27029_15_gram64_run0.bind (run row27029Orientation.signs 17 0x42b664b363524231213064a932b8a475a6b365b3a38263528271742121b0a2805410)) = box27029_15_gram64_run32 := by decide +kernel

private theorem box27029_15_gram64_run : box27029_15_gram62_right.bind (run row27029Orientation.signs 49 0x42b664b363524231213064a932b8a475a6b365b3a38263528271742121b0a2805410321074b871b5ba7565b382b381436352a3b132b1b251b051a0514231b721502121b0b2105210a3b5a1b5ba7563b465b384b353b150b1b781b431b031b7213210) = box27029_15_gram64_run32 :=
  run_from_eq row27029Orientation.signs 32 17 0x42b664b363524231213064a932b8a475a6b365b3a38263528271742121b0a2805410321074b871b5ba7565b382b381436352a3b132b1b251b051a0514231b721502121b0b2105210a3b5a1b5ba7563b465b384b353b150b1b781b431b031b7213210 box27029_15_gram64_run0_eq (box27029_15_gram64_run32_eq)

def box27029_15_gram64 : Tree 12 := .close 49 0x42b664b363524231213064a932b8a475a6b365b3a38263528271742121b0a2805410321074b871b5ba7565b382b381436352a3b132b1b251b051a0514231b721502121b0b2105210a3b5a1b5ba7563b465b384b353b150b1b781b431b031b7213210
private theorem box27029_15_gram64_checked : box27029_15_gram64.checkToFrom row27029Orientation.signs (fun _ => false) box27029_15_gram62_right = true :=
  Tree.checkToFrom_close_eq box27029_15_gram64_run (by decide +kernel)

def box27029_15_gram62 : Tree 12 := .split 24 0xb25142302130632032102130321065b23280218082b38043b2103210a3b893b463b484b380b3b253605250b1b431b031 1 11 (99479285666999) box27029_15_gram63 box27029_15_gram64
private theorem box27029_15_gram62_checked : box27029_15_gram62.checkToFrom row27029Orientation.signs (fun _ => false) box27029_15_gram56_right = true :=
  Tree.checkToFrom_split_eq box27029_15_gram62_run box27029_15_gram62_left_eq box27029_15_gram62_right_eq box27029_15_gram63_checked box27029_15_gram64_checked

def box27029_15_gram56 : Tree 12 := .split 8 0xb041b431b45154105431502121b553b1 3 11 (-46196566651279) box27029_15_gram57 box27029_15_gram62
theorem box27029_15_gram56_checked : box27029_15_gram56.checkToFrom row27029Orientation.signs (fun _ => false) box27029_15_gram55_left = true :=
  Tree.checkToFrom_split_eq box27029_15_gram56_run box27029_15_gram56_left_eq box27029_15_gram56_right_eq box27029_15_gram57_checked box27029_15_gram62_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
