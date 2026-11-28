module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box05.Bounds

/-! # Gram checks for row 18909 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_5_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram128_left.bind (run row18909Orientation.signs 1 0x6397))).map Grid.toRows)
private def box18909_5_gram129_run0 : Option (Grid 12) := box18909_5_gram129_run0Rows.map Grid.ofRows
private theorem box18909_5_gram129_run0_eq : (box18909_5_gram128_left.bind (run row18909Orientation.signs 1 0x6397)) = box18909_5_gram129_run0 := by decide +kernel

private theorem box18909_5_gram129_run : box18909_5_gram128_left.bind (run row18909Orientation.signs 1 0x6397) = box18909_5_gram129_run0 :=
  box18909_5_gram129_run0_eq

private def box18909_5_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram129_run0 0 0 5 9 (92181634401681) false).map Grid.toRows)
private def box18909_5_gram129_left : Option (Grid 12) := box18909_5_gram129_leftRows.map Grid.ofRows
private theorem box18909_5_gram129_left_eq : splitChild? row18909Orientation.signs box18909_5_gram129_run0 0 0 5 9 (92181634401681) false = box18909_5_gram129_left := by decide +kernel

private def box18909_5_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram129_run0 0 0 5 9 (92181634401681) true).map Grid.toRows)
private def box18909_5_gram129_right : Option (Grid 12) := box18909_5_gram129_rightRows.map Grid.ofRows
private theorem box18909_5_gram129_right_eq : splitChild? row18909Orientation.signs box18909_5_gram129_run0 0 0 5 9 (92181634401681) true = box18909_5_gram129_right := by decide +kernel

private def box18909_5_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram129_left.bind (run row18909Orientation.signs 4 0x7253759392539051))).map Grid.toRows)
private def box18909_5_gram130_run0 : Option (Grid 12) := box18909_5_gram130_run0Rows.map Grid.ofRows
private theorem box18909_5_gram130_run0_eq : (box18909_5_gram129_left.bind (run row18909Orientation.signs 4 0x7253759392539051)) = box18909_5_gram130_run0 := by decide +kernel

private theorem box18909_5_gram130_run : box18909_5_gram129_left.bind (run row18909Orientation.signs 4 0x7253759392539051) = box18909_5_gram130_run0 :=
  box18909_5_gram130_run0_eq

private def box18909_5_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram130_run0 0 0 1 9 (50091510373168) false).map Grid.toRows)
private def box18909_5_gram130_left : Option (Grid 12) := box18909_5_gram130_leftRows.map Grid.ofRows
private theorem box18909_5_gram130_left_eq : splitChild? row18909Orientation.signs box18909_5_gram130_run0 0 0 1 9 (50091510373168) false = box18909_5_gram130_left := by decide +kernel

private def box18909_5_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram130_run0 0 0 1 9 (50091510373168) true).map Grid.toRows)
private def box18909_5_gram130_right : Option (Grid 12) := box18909_5_gram130_rightRows.map Grid.ofRows
private theorem box18909_5_gram130_right_eq : splitChild? row18909Orientation.signs box18909_5_gram130_run0 0 0 1 9 (50091510373168) true = box18909_5_gram130_right := by decide +kernel

private def box18909_5_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram130_left.bind (run row18909Orientation.signs 11 0xa195a971a195a9714251a19561947491549172919251))).map Grid.toRows)
private def box18909_5_gram131_run0 : Option (Grid 12) := box18909_5_gram131_run0Rows.map Grid.ofRows
private theorem box18909_5_gram131_run0_eq : (box18909_5_gram130_left.bind (run row18909Orientation.signs 11 0xa195a971a195a9714251a19561947491549172919251)) = box18909_5_gram131_run0 := by decide +kernel

private theorem box18909_5_gram131_run : box18909_5_gram130_left.bind (run row18909Orientation.signs 11 0xa195a971a195a9714251a19561947491549172919251) = box18909_5_gram131_run0 :=
  box18909_5_gram131_run0_eq

private def box18909_5_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram131_run0 0 0 3 9 (-89116408366095) false).map Grid.toRows)
private def box18909_5_gram131_left : Option (Grid 12) := box18909_5_gram131_leftRows.map Grid.ofRows
private theorem box18909_5_gram131_left_eq : splitChild? row18909Orientation.signs box18909_5_gram131_run0 0 0 3 9 (-89116408366095) false = box18909_5_gram131_left := by decide +kernel

private def box18909_5_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram131_run0 0 0 3 9 (-89116408366095) true).map Grid.toRows)
private def box18909_5_gram131_right : Option (Grid 12) := box18909_5_gram131_rightRows.map Grid.ofRows
private theorem box18909_5_gram131_right_eq : splitChild? row18909Orientation.signs box18909_5_gram131_run0 0 0 3 9 (-89116408366095) true = box18909_5_gram131_right := by decide +kernel

private def box18909_5_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram131_left.bind (run row18909Orientation.signs 22 0x429692a5617276916491a971a195617272a17691a291a971a19561526532a971639063977293719343919031))).map Grid.toRows)
private def box18909_5_gram132_run0 : Option (Grid 12) := box18909_5_gram132_run0Rows.map Grid.ofRows
private theorem box18909_5_gram132_run0_eq : (box18909_5_gram131_left.bind (run row18909Orientation.signs 22 0x429692a5617276916491a971a195617272a17691a291a971a19561526532a971639063977293719343919031)) = box18909_5_gram132_run0 := by decide +kernel

private theorem box18909_5_gram132_run : box18909_5_gram131_left.bind (run row18909Orientation.signs 22 0x429692a5617276916491a971a195617272a17691a291a971a19561526532a971639063977293719343919031) = box18909_5_gram132_run0 :=
  box18909_5_gram132_run0_eq

private def box18909_5_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram132_run0 0 0 5 9 (73863735497860) false).map Grid.toRows)
private def box18909_5_gram132_left : Option (Grid 12) := box18909_5_gram132_leftRows.map Grid.ofRows
private theorem box18909_5_gram132_left_eq : splitChild? row18909Orientation.signs box18909_5_gram132_run0 0 0 5 9 (73863735497860) false = box18909_5_gram132_left := by decide +kernel

private def box18909_5_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram132_run0 0 0 5 9 (73863735497860) true).map Grid.toRows)
private def box18909_5_gram132_right : Option (Grid 12) := box18909_5_gram132_rightRows.map Grid.ofRows
private theorem box18909_5_gram132_right_eq : splitChild? row18909Orientation.signs box18909_5_gram132_run0 0 0 5 9 (73863735497860) true = box18909_5_gram132_right := by decide +kernel

private def box18909_5_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram132_left.bind (run row18909Orientation.signs 21 0x6395814361726532769121303210617272a12130321053976395219592a5a19575a1a291a971a951a195))).map Grid.toRows)
private def box18909_5_gram133_run0 : Option (Grid 12) := box18909_5_gram133_run0Rows.map Grid.ofRows
private theorem box18909_5_gram133_run0_eq : (box18909_5_gram132_left.bind (run row18909Orientation.signs 21 0x6395814361726532769121303210617272a12130321053976395219592a5a19575a1a291a971a951a195)) = box18909_5_gram133_run0 := by decide +kernel

private theorem box18909_5_gram133_run : box18909_5_gram132_left.bind (run row18909Orientation.signs 21 0x6395814361726532769121303210617272a12130321053976395219592a5a19575a1a291a971a951a195) = box18909_5_gram133_run0 :=
  box18909_5_gram133_run0_eq

private def box18909_5_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram133_run0 0 0 1 9 (34537532305427) false).map Grid.toRows)
private def box18909_5_gram133_left : Option (Grid 12) := box18909_5_gram133_leftRows.map Grid.ofRows
private theorem box18909_5_gram133_left_eq : splitChild? row18909Orientation.signs box18909_5_gram133_run0 0 0 1 9 (34537532305427) false = box18909_5_gram133_left := by decide +kernel

private def box18909_5_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram133_run0 0 0 1 9 (34537532305427) true).map Grid.toRows)
private def box18909_5_gram133_right : Option (Grid 12) := box18909_5_gram133_rightRows.map Grid.ofRows
private theorem box18909_5_gram133_right_eq : splitChild? row18909Orientation.signs box18909_5_gram133_run0 0 0 1 9 (34537532305427) true = box18909_5_gram133_right := by decide +kernel

private def box18909_5_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram133_left.bind (run row18909Orientation.signs 32 0x86536392653292a15391a29192518541a9312130321086ba63ba85a953a981a9b3a893a7a397a8b6a1958653215385436532a891a69185915491a39153914391a971a95185419831))).map Grid.toRows)
private def box18909_5_gram134_run0 : Option (Grid 12) := box18909_5_gram134_run0Rows.map Grid.ofRows
private theorem box18909_5_gram134_run0_eq : (box18909_5_gram133_left.bind (run row18909Orientation.signs 32 0x86536392653292a15391a29192518541a9312130321086ba63ba85a953a981a9b3a893a7a397a8b6a1958653215385436532a891a69185915491a39153914391a971a95185419831)) = box18909_5_gram134_run0 := by decide +kernel

private def box18909_5_gram134_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram134_run0.bind (run row18909Orientation.signs 4 0x86536392653292a1))).map Grid.toRows)
private def box18909_5_gram134_run32 : Option (Grid 12) := box18909_5_gram134_run32Rows.map Grid.ofRows
private theorem box18909_5_gram134_run32_eq : (box18909_5_gram134_run0.bind (run row18909Orientation.signs 4 0x86536392653292a1)) = box18909_5_gram134_run32 := by decide +kernel

private theorem box18909_5_gram134_run : box18909_5_gram133_left.bind (run row18909Orientation.signs 36 0x86536392653292a15391a29192518541a9312130321086ba63ba85a953a981a9b3a893a7a397a8b6a1958653215385436532a891a69185915491a39153914391a971a95185419831) = box18909_5_gram134_run32 :=
  run_from_eq row18909Orientation.signs 32 4 0x86536392653292a15391a29192518541a9312130321086ba63ba85a953a981a9b3a893a7a397a8b6a1958653215385436532a891a69185915491a39153914391a971a95185419831 box18909_5_gram134_run0_eq (box18909_5_gram134_run32_eq)

def box18909_5_gram134 : Tree 12 := .close 36 0x86536392653292a15391a29192518541a9312130321086ba63ba85a953a981a9b3a893a7a397a8b6a1958653215385436532a891a69185915491a39153914391a971a95185419831
private theorem box18909_5_gram134_checked : box18909_5_gram134.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram133_left = true :=
  Tree.checkToFrom_close_eq box18909_5_gram134_run (by decide +kernel)

private def box18909_5_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram133_right.bind (run row18909Orientation.signs 4 0x2196619464535491))).map Grid.toRows)
private def box18909_5_gram135_run0 : Option (Grid 12) := box18909_5_gram135_run0Rows.map Grid.ofRows
private theorem box18909_5_gram135_run0_eq : (box18909_5_gram133_right.bind (run row18909Orientation.signs 4 0x2196619464535491)) = box18909_5_gram135_run0 := by decide +kernel

private theorem box18909_5_gram135_run : box18909_5_gram133_right.bind (run row18909Orientation.signs 4 0x2196619464535491) = box18909_5_gram135_run0 :=
  box18909_5_gram135_run0_eq

def box18909_5_gram135 : Tree 12 := .close 4 0x2196619464535491
private theorem box18909_5_gram135_checked : box18909_5_gram135.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram133_right = true :=
  Tree.checkToFrom_close_eq box18909_5_gram135_run (by decide +kernel)

def box18909_5_gram133 : Tree 12 := .split 21 0x6395814361726532769121303210617272a12130321053976395219592a5a19575a1a291a971a951a195 1 9 (34537532305427) box18909_5_gram134 box18909_5_gram135
private theorem box18909_5_gram133_checked : box18909_5_gram133.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram132_left = true :=
  Tree.checkToFrom_split_eq box18909_5_gram133_run box18909_5_gram133_left_eq box18909_5_gram133_right_eq box18909_5_gram134_checked box18909_5_gram135_checked

private def box18909_5_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram132_right.bind (run row18909Orientation.signs 32 0xa210219692a591a5a195619491a36472a05272a176917491a391a2917291a9519251a9314231a03121303210a397429692a591a5a19521956472a05272a17691a2917291a95192514231))).map Grid.toRows)
private def box18909_5_gram136_run0 : Option (Grid 12) := box18909_5_gram136_run0Rows.map Grid.ofRows
private theorem box18909_5_gram136_run0_eq : (box18909_5_gram132_right.bind (run row18909Orientation.signs 32 0xa210219692a591a5a195619491a36472a05272a176917491a391a2917291a9519251a9314231a03121303210a397429692a591a5a19521956472a05272a17691a2917291a95192514231)) = box18909_5_gram136_run0 := by decide +kernel

private def box18909_5_gram136_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram136_run0.bind (run row18909Orientation.signs 5 0xa210219692a591a5a195))).map Grid.toRows)
private def box18909_5_gram136_run32 : Option (Grid 12) := box18909_5_gram136_run32Rows.map Grid.ofRows
private theorem box18909_5_gram136_run32_eq : (box18909_5_gram136_run0.bind (run row18909Orientation.signs 5 0xa210219692a591a5a195)) = box18909_5_gram136_run32 := by decide +kernel

private theorem box18909_5_gram136_run : box18909_5_gram132_right.bind (run row18909Orientation.signs 37 0xa210219692a591a5a195619491a36472a05272a176917491a391a2917291a9519251a9314231a03121303210a397429692a591a5a19521956472a05272a17691a2917291a95192514231) = box18909_5_gram136_run32 :=
  run_from_eq row18909Orientation.signs 32 5 0xa210219692a591a5a195619491a36472a05272a176917491a391a2917291a9519251a9314231a03121303210a397429692a591a5a19521956472a05272a17691a2917291a95192514231 box18909_5_gram136_run0_eq (box18909_5_gram136_run32_eq)

def box18909_5_gram136 : Tree 12 := .close 37 0xa210219692a591a5a195619491a36472a05272a176917491a391a2917291a9519251a9314231a03121303210a397429692a591a5a19521956472a05272a17691a2917291a95192514231
private theorem box18909_5_gram136_checked : box18909_5_gram136.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram132_right = true :=
  Tree.checkToFrom_close_eq box18909_5_gram136_run (by decide +kernel)

def box18909_5_gram132 : Tree 12 := .split 22 0x429692a5617276916491a971a195617272a17691a291a971a19561526532a971639063977293719343919031 5 9 (73863735497860) box18909_5_gram133 box18909_5_gram136
private theorem box18909_5_gram132_checked : box18909_5_gram132.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram131_left = true :=
  Tree.checkToFrom_split_eq box18909_5_gram132_run box18909_5_gram132_left_eq box18909_5_gram132_right_eq box18909_5_gram133_checked box18909_5_gram136_checked

private def box18909_5_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram131_right.bind (run row18909Orientation.signs 32 0x81424281823142314280213032108296219380439832813292318231403143212130321082964296928621939853865363926472853265322130321082967296925185419831923182314231213032102193985386538143639265329251854143212130321042967293219381436472769192519231423143212130321072964296729321936472617272a17691a2919251923142314380213032104296769364937293219363926192615265329251405192315031639021303210659321935391923190316390))).map Grid.toRows)
private def box18909_5_gram137_run0 : Option (Grid 12) := box18909_5_gram137_run0Rows.map Grid.ofRows
private theorem box18909_5_gram137_run0_eq : (box18909_5_gram131_right.bind (run row18909Orientation.signs 32 0x81424281823142314280213032108296219380439832813292318231403143212130321082964296928621939853865363926472853265322130321082967296925185419831923182314231213032102193985386538143639265329251854143212130321042967293219381436472769192519231423143212130321072964296729321936472617272a17691a2919251923142314380213032104296769364937293219363926192615265329251405192315031639021303210659321935391923190316390)) = box18909_5_gram137_run0 := by decide +kernel

private def box18909_5_gram137_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram137_run0.bind (run row18909Orientation.signs 32 0x81424281823142314280213032108296219380439832813292318231403143212130321082964296928621939853865363926472853265322130321082967296925185419831923182314231213032102193985386538143639265329251854143212130321042967293219381436472769192519231423143212130321072964296729321936472))).map Grid.toRows)
private def box18909_5_gram137_run32 : Option (Grid 12) := box18909_5_gram137_run32Rows.map Grid.ofRows
private theorem box18909_5_gram137_run32_eq : (box18909_5_gram137_run0.bind (run row18909Orientation.signs 32 0x81424281823142314280213032108296219380439832813292318231403143212130321082964296928621939853865363926472853265322130321082967296925185419831923182314231213032102193985386538143639265329251854143212130321042967293219381436472769192519231423143212130321072964296729321936472)) = box18909_5_gram137_run32 := by decide +kernel

private def box18909_5_gram137_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram137_run32.bind (run row18909Orientation.signs 32 0x814242818231423142802130321082962193804398328132923182314031432121303210829642969286219398538653639264728532653221303210829672969251854198319231))).map Grid.toRows)
private def box18909_5_gram137_run64 : Option (Grid 12) := box18909_5_gram137_run64Rows.map Grid.ofRows
private theorem box18909_5_gram137_run64_eq : (box18909_5_gram137_run32.bind (run row18909Orientation.signs 32 0x814242818231423142802130321082962193804398328132923182314031432121303210829642969286219398538653639264728532653221303210829672969251854198319231)) = box18909_5_gram137_run64 := by decide +kernel

private def box18909_5_gram137_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram137_run64.bind (run row18909Orientation.signs 4 0x8142428182314231))).map Grid.toRows)
private def box18909_5_gram137_run96 : Option (Grid 12) := box18909_5_gram137_run96Rows.map Grid.ofRows
private theorem box18909_5_gram137_run96_eq : (box18909_5_gram137_run64.bind (run row18909Orientation.signs 4 0x8142428182314231)) = box18909_5_gram137_run96 := by decide +kernel

private theorem box18909_5_gram137_run : box18909_5_gram131_right.bind (run row18909Orientation.signs 100 0x81424281823142314280213032108296219380439832813292318231403143212130321082964296928621939853865363926472853265322130321082967296925185419831923182314231213032102193985386538143639265329251854143212130321042967293219381436472769192519231423143212130321072964296729321936472617272a17691a2919251923142314380213032104296769364937293219363926192615265329251405192315031639021303210659321935391923190316390) = box18909_5_gram137_run96 :=
  run_from_eq row18909Orientation.signs 32 68 0x81424281823142314280213032108296219380439832813292318231403143212130321082964296928621939853865363926472853265322130321082967296925185419831923182314231213032102193985386538143639265329251854143212130321042967293219381436472769192519231423143212130321072964296729321936472617272a17691a2919251923142314380213032104296769364937293219363926192615265329251405192315031639021303210659321935391923190316390 box18909_5_gram137_run0_eq (run_from_eq row18909Orientation.signs 32 36 0x81424281823142314280213032108296219380439832813292318231403143212130321082964296928621939853865363926472853265322130321082967296925185419831923182314231213032102193985386538143639265329251854143212130321042967293219381436472769192519231423143212130321072964296729321936472 box18909_5_gram137_run32_eq (run_from_eq row18909Orientation.signs 32 4 0x814242818231423142802130321082962193804398328132923182314031432121303210829642969286219398538653639264728532653221303210829672969251854198319231 box18909_5_gram137_run64_eq (box18909_5_gram137_run96_eq)))

def box18909_5_gram137 : Tree 12 := .close 100 0x81424281823142314280213032108296219380439832813292318231403143212130321082964296928621939853865363926472853265322130321082967296925185419831923182314231213032102193985386538143639265329251854143212130321042967293219381436472769192519231423143212130321072964296729321936472617272a17691a2919251923142314380213032104296769364937293219363926192615265329251405192315031639021303210659321935391923190316390
private theorem box18909_5_gram137_checked : box18909_5_gram137.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram131_right = true :=
  Tree.checkToFrom_close_eq box18909_5_gram137_run (by decide +kernel)

def box18909_5_gram131 : Tree 12 := .split 11 0xa195a971a195a9714251a19561947491549172919251 3 9 (-89116408366095) box18909_5_gram132 box18909_5_gram137
private theorem box18909_5_gram131_checked : box18909_5_gram131.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram130_left = true :=
  Tree.checkToFrom_split_eq box18909_5_gram131_run box18909_5_gram131_left_eq box18909_5_gram131_right_eq box18909_5_gram132_checked box18909_5_gram137_checked

private def box18909_5_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram130_right.bind (run row18909Orientation.signs 2 0x54919051))).map Grid.toRows)
private def box18909_5_gram138_run0 : Option (Grid 12) := box18909_5_gram138_run0Rows.map Grid.ofRows
private theorem box18909_5_gram138_run0_eq : (box18909_5_gram130_right.bind (run row18909Orientation.signs 2 0x54919051)) = box18909_5_gram138_run0 := by decide +kernel

private theorem box18909_5_gram138_run : box18909_5_gram130_right.bind (run row18909Orientation.signs 2 0x54919051) = box18909_5_gram138_run0 :=
  box18909_5_gram138_run0_eq

private def box18909_5_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram138_run0 0 0 3 9 (-89116408366095) false).map Grid.toRows)
private def box18909_5_gram138_left : Option (Grid 12) := box18909_5_gram138_leftRows.map Grid.ofRows
private theorem box18909_5_gram138_left_eq : splitChild? row18909Orientation.signs box18909_5_gram138_run0 0 0 3 9 (-89116408366095) false = box18909_5_gram138_left := by decide +kernel

private def box18909_5_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram138_run0 0 0 3 9 (-89116408366095) true).map Grid.toRows)
private def box18909_5_gram138_right : Option (Grid 12) := box18909_5_gram138_rightRows.map Grid.ofRows
private theorem box18909_5_gram138_right_eq : splitChild? row18909Orientation.signs box18909_5_gram138_run0 0 0 3 9 (-89116408366095) true = box18909_5_gram138_right := by decide +kernel

private def box18909_5_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram138_left.bind (run row18909Orientation.signs 21 0x653265916321213032102196639561956194645361526532639163956194645392536532639063974391))).map Grid.toRows)
private def box18909_5_gram139_run0 : Option (Grid 12) := box18909_5_gram139_run0Rows.map Grid.ofRows
private theorem box18909_5_gram139_run0_eq : (box18909_5_gram138_left.bind (run row18909Orientation.signs 21 0x653265916321213032102196639561956194645361526532639163956194645392536532639063974391)) = box18909_5_gram139_run0 := by decide +kernel

private theorem box18909_5_gram139_run : box18909_5_gram138_left.bind (run row18909Orientation.signs 21 0x653265916321213032102196639561956194645361526532639163956194645392536532639063974391) = box18909_5_gram139_run0 :=
  box18909_5_gram139_run0_eq

def box18909_5_gram139 : Tree 12 := .close 21 0x653265916321213032102196639561956194645361526532639163956194645392536532639063974391
private theorem box18909_5_gram139_checked : box18909_5_gram139.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram138_left = true :=
  Tree.checkToFrom_close_eq box18909_5_gram139_run (by decide +kernel)

private def box18909_5_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram138_right.bind (run row18909Orientation.signs 15 0xa195a971a195a971a195a971a195a971a195725374917593719390316390))).map Grid.toRows)
private def box18909_5_gram140_run0 : Option (Grid 12) := box18909_5_gram140_run0Rows.map Grid.ofRows
private theorem box18909_5_gram140_run0_eq : (box18909_5_gram138_right.bind (run row18909Orientation.signs 15 0xa195a971a195a971a195a971a195a971a195725374917593719390316390)) = box18909_5_gram140_run0 := by decide +kernel

private theorem box18909_5_gram140_run : box18909_5_gram138_right.bind (run row18909Orientation.signs 15 0xa195a971a195a971a195a971a195a971a195725374917593719390316390) = box18909_5_gram140_run0 :=
  box18909_5_gram140_run0_eq

private def box18909_5_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram140_run0 0 0 5 9 (73863735497860) false).map Grid.toRows)
private def box18909_5_gram140_left : Option (Grid 12) := box18909_5_gram140_leftRows.map Grid.ofRows
private theorem box18909_5_gram140_left_eq : splitChild? row18909Orientation.signs box18909_5_gram140_run0 0 0 5 9 (73863735497860) false = box18909_5_gram140_left := by decide +kernel

private def box18909_5_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram140_run0 0 0 5 9 (73863735497860) true).map Grid.toRows)
private def box18909_5_gram140_right : Option (Grid 12) := box18909_5_gram140_rightRows.map Grid.ofRows
private theorem box18909_5_gram140_right_eq : splitChild? row18909Orientation.signs box18909_5_gram140_run0 0 0 5 9 (73863735497860) true = box18909_5_gram140_right := by decide +kernel

private def box18909_5_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram140_left.bind (run row18909Orientation.signs 22 0x9165619464539162615265326391213032102196619464536395615265326593439163904395925354919051))).map Grid.toRows)
private def box18909_5_gram141_run0 : Option (Grid 12) := box18909_5_gram141_run0Rows.map Grid.ofRows
private theorem box18909_5_gram141_run0_eq : (box18909_5_gram140_left.bind (run row18909Orientation.signs 22 0x9165619464539162615265326391213032102196619464536395615265326593439163904395925354919051)) = box18909_5_gram141_run0 := by decide +kernel

private theorem box18909_5_gram141_run : box18909_5_gram140_left.bind (run row18909Orientation.signs 22 0x9165619464539162615265326391213032102196619464536395615265326593439163904395925354919051) = box18909_5_gram141_run0 :=
  box18909_5_gram141_run0_eq

def box18909_5_gram141 : Tree 12 := .close 22 0x9165619464539162615265326391213032102196619464536395615265326593439163904395925354919051
private theorem box18909_5_gram141_checked : box18909_5_gram141.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram140_left = true :=
  Tree.checkToFrom_close_eq box18909_5_gram141_run (by decide +kernel)

private def box18909_5_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram140_right.bind (run row18909Orientation.signs 32 0x92a56194a971a2516475729375a1a195a97192a5a1957691a971a251a19576a1a691a971a19561526532a97163904395a19575936593925354917291a97192519051))).map Grid.toRows)
private def box18909_5_gram142_run0 : Option (Grid 12) := box18909_5_gram142_run0Rows.map Grid.ofRows
private theorem box18909_5_gram142_run0_eq : (box18909_5_gram140_right.bind (run row18909Orientation.signs 32 0x92a56194a971a2516475729375a1a195a97192a5a1957691a971a251a19576a1a691a971a19561526532a97163904395a19575936593925354917291a97192519051)) = box18909_5_gram142_run0 := by decide +kernel

private def box18909_5_gram142_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram142_run0.bind (run row18909Orientation.signs 1 0x92a5))).map Grid.toRows)
private def box18909_5_gram142_run32 : Option (Grid 12) := box18909_5_gram142_run32Rows.map Grid.ofRows
private theorem box18909_5_gram142_run32_eq : (box18909_5_gram142_run0.bind (run row18909Orientation.signs 1 0x92a5)) = box18909_5_gram142_run32 := by decide +kernel

private theorem box18909_5_gram142_run : box18909_5_gram140_right.bind (run row18909Orientation.signs 33 0x92a56194a971a2516475729375a1a195a97192a5a1957691a971a251a19576a1a691a971a19561526532a97163904395a19575936593925354917291a97192519051) = box18909_5_gram142_run32 :=
  run_from_eq row18909Orientation.signs 32 1 0x92a56194a971a2516475729375a1a195a97192a5a1957691a971a251a19576a1a691a971a19561526532a97163904395a19575936593925354917291a97192519051 box18909_5_gram142_run0_eq (box18909_5_gram142_run32_eq)

private def box18909_5_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram142_run32 0 0 1 9 (65645488440909) false).map Grid.toRows)
private def box18909_5_gram142_left : Option (Grid 12) := box18909_5_gram142_leftRows.map Grid.ofRows
private theorem box18909_5_gram142_left_eq : splitChild? row18909Orientation.signs box18909_5_gram142_run32 0 0 1 9 (65645488440909) false = box18909_5_gram142_left := by decide +kernel

private def box18909_5_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram142_run32 0 0 1 9 (65645488440909) true).map Grid.toRows)
private def box18909_5_gram142_right : Option (Grid 12) := box18909_5_gram142_rightRows.map Grid.ofRows
private theorem box18909_5_gram142_right_eq : splitChild? row18909Orientation.signs box18909_5_gram142_run32 0 0 1 9 (65645488440909) true = box18909_5_gram142_right := by decide +kernel

private def box18909_5_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram142_left.bind (run row18909Orientation.signs 32 0x706460737643704360436392647263724372746276427432643272a176916391a2917291a971924192314231403143216390213032104296219692a5a195647561947593719364536172653272a176917491549153914391a291a971a9519031))).map Grid.toRows)
private def box18909_5_gram143_run0 : Option (Grid 12) := box18909_5_gram143_run0Rows.map Grid.ofRows
private theorem box18909_5_gram143_run0_eq : (box18909_5_gram142_left.bind (run row18909Orientation.signs 32 0x706460737643704360436392647263724372746276427432643272a176916391a2917291a971924192314231403143216390213032104296219692a5a195647561947593719364536172653272a176917491549153914391a291a971a9519031)) = box18909_5_gram143_run0 := by decide +kernel

private def box18909_5_gram143_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram143_run0.bind (run row18909Orientation.signs 16 0x706460737643704360436392647263724372746276427432643272a176916391))).map Grid.toRows)
private def box18909_5_gram143_run32 : Option (Grid 12) := box18909_5_gram143_run32Rows.map Grid.ofRows
private theorem box18909_5_gram143_run32_eq : (box18909_5_gram143_run0.bind (run row18909Orientation.signs 16 0x706460737643704360436392647263724372746276427432643272a176916391)) = box18909_5_gram143_run32 := by decide +kernel

private theorem box18909_5_gram143_run : box18909_5_gram142_left.bind (run row18909Orientation.signs 48 0x706460737643704360436392647263724372746276427432643272a176916391a2917291a971924192314231403143216390213032104296219692a5a195647561947593719364536172653272a176917491549153914391a291a971a9519031) = box18909_5_gram143_run32 :=
  run_from_eq row18909Orientation.signs 32 16 0x706460737643704360436392647263724372746276427432643272a176916391a2917291a971924192314231403143216390213032104296219692a5a195647561947593719364536172653272a176917491549153914391a291a971a9519031 box18909_5_gram143_run0_eq (box18909_5_gram143_run32_eq)

def box18909_5_gram143 : Tree 12 := .close 48 0x706460737643704360436392647263724372746276427432643272a176916391a2917291a971924192314231403143216390213032104296219692a5a195647561947593719364536172653272a176917491549153914391a291a971a9519031
private theorem box18909_5_gram143_checked : box18909_5_gram143.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram142_left = true :=
  Tree.checkToFrom_close_eq box18909_5_gram143_run (by decide +kernel)

private def box18909_5_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram142_right.bind (run row18909Orientation.signs 18 0x514254325341423143212130321042962196647561946453615265327491549163914391))).map Grid.toRows)
private def box18909_5_gram144_run0 : Option (Grid 12) := box18909_5_gram144_run0Rows.map Grid.ofRows
private theorem box18909_5_gram144_run0_eq : (box18909_5_gram142_right.bind (run row18909Orientation.signs 18 0x514254325341423143212130321042962196647561946453615265327491549163914391)) = box18909_5_gram144_run0 := by decide +kernel

private theorem box18909_5_gram144_run : box18909_5_gram142_right.bind (run row18909Orientation.signs 18 0x514254325341423143212130321042962196647561946453615265327491549163914391) = box18909_5_gram144_run0 :=
  box18909_5_gram144_run0_eq

def box18909_5_gram144 : Tree 12 := .close 18 0x514254325341423143212130321042962196647561946453615265327491549163914391
private theorem box18909_5_gram144_checked : box18909_5_gram144.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram142_right = true :=
  Tree.checkToFrom_close_eq box18909_5_gram144_run (by decide +kernel)

def box18909_5_gram142 : Tree 12 := .split 33 0x92a56194a971a2516475729375a1a195a97192a5a1957691a971a251a19576a1a691a971a19561526532a97163904395a19575936593925354917291a97192519051 1 9 (65645488440909) box18909_5_gram143 box18909_5_gram144
private theorem box18909_5_gram142_checked : box18909_5_gram142.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram140_right = true :=
  Tree.checkToFrom_split_eq box18909_5_gram142_run box18909_5_gram142_left_eq box18909_5_gram142_right_eq box18909_5_gram143_checked box18909_5_gram144_checked

def box18909_5_gram140 : Tree 12 := .split 15 0xa195a971a195a971a195a971a195a971a195725374917593719390316390 5 9 (73863735497860) box18909_5_gram141 box18909_5_gram142
private theorem box18909_5_gram140_checked : box18909_5_gram140.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram138_right = true :=
  Tree.checkToFrom_split_eq box18909_5_gram140_run box18909_5_gram140_left_eq box18909_5_gram140_right_eq box18909_5_gram141_checked box18909_5_gram142_checked

def box18909_5_gram138 : Tree 12 := .split 2 0x54919051 3 9 (-89116408366095) box18909_5_gram139 box18909_5_gram140
private theorem box18909_5_gram138_checked : box18909_5_gram138.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram130_right = true :=
  Tree.checkToFrom_split_eq box18909_5_gram138_run box18909_5_gram138_left_eq box18909_5_gram138_right_eq box18909_5_gram139_checked box18909_5_gram140_checked

def box18909_5_gram130 : Tree 12 := .split 4 0x7253759392539051 1 9 (50091510373168) box18909_5_gram131 box18909_5_gram138
private theorem box18909_5_gram130_checked : box18909_5_gram130.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram129_left = true :=
  Tree.checkToFrom_split_eq box18909_5_gram130_run box18909_5_gram130_left_eq box18909_5_gram130_right_eq box18909_5_gram131_checked box18909_5_gram138_checked

private def box18909_5_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram129_right.bind (run row18909Orientation.signs 5 0xa195a971a195a971a195))).map Grid.toRows)
private def box18909_5_gram145_run0 : Option (Grid 12) := box18909_5_gram145_run0Rows.map Grid.ofRows
private theorem box18909_5_gram145_run0_eq : (box18909_5_gram129_right.bind (run row18909Orientation.signs 5 0xa195a971a195a971a195)) = box18909_5_gram145_run0 := by decide +kernel

private theorem box18909_5_gram145_run : box18909_5_gram129_right.bind (run row18909Orientation.signs 5 0xa195a971a195a971a195) = box18909_5_gram145_run0 :=
  box18909_5_gram145_run0_eq

private def box18909_5_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram145_run0 0 0 1 9 (50091510373168) false).map Grid.toRows)
private def box18909_5_gram145_left : Option (Grid 12) := box18909_5_gram145_leftRows.map Grid.ofRows
private theorem box18909_5_gram145_left_eq : splitChild? row18909Orientation.signs box18909_5_gram145_run0 0 0 1 9 (50091510373168) false = box18909_5_gram145_left := by decide +kernel

private def box18909_5_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram145_run0 0 0 1 9 (50091510373168) true).map Grid.toRows)
private def box18909_5_gram145_right : Option (Grid 12) := box18909_5_gram145_rightRows.map Grid.ofRows
private theorem box18909_5_gram145_right_eq : splitChild? row18909Orientation.signs box18909_5_gram145_run0 0 0 1 9 (50091510373168) true = box18909_5_gram145_right := by decide +kernel

private def box18909_5_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram145_left.bind (run row18909Orientation.signs 29 0xa93193a7a397a195a3525391a291a971a95192512130321093a791a5a1952193a352a291a971a951925121303210a1952193a971a95192519231))).map Grid.toRows)
private def box18909_5_gram146_run0 : Option (Grid 12) := box18909_5_gram146_run0Rows.map Grid.ofRows
private theorem box18909_5_gram146_run0_eq : (box18909_5_gram145_left.bind (run row18909Orientation.signs 29 0xa93193a7a397a195a3525391a291a971a95192512130321093a791a5a1952193a352a291a971a951925121303210a1952193a971a95192519231)) = box18909_5_gram146_run0 := by decide +kernel

private theorem box18909_5_gram146_run : box18909_5_gram145_left.bind (run row18909Orientation.signs 29 0xa93193a7a397a195a3525391a291a971a95192512130321093a791a5a1952193a352a291a971a951925121303210a1952193a971a95192519231) = box18909_5_gram146_run0 :=
  box18909_5_gram146_run0_eq

def box18909_5_gram146 : Tree 12 := .close 29 0xa93193a7a397a195a3525391a291a971a95192512130321093a791a5a1952193a352a291a971a951925121303210a1952193a971a95192519231
private theorem box18909_5_gram146_checked : box18909_5_gram146.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram145_left = true :=
  Tree.checkToFrom_close_eq box18909_5_gram146_run (by decide +kernel)

private def box18909_5_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram145_right.bind (run row18909Orientation.signs 12 0xa971a95175a1a195a971a951a195a971a951a19574919051))).map Grid.toRows)
private def box18909_5_gram147_run0 : Option (Grid 12) := box18909_5_gram147_run0Rows.map Grid.ofRows
private theorem box18909_5_gram147_run0_eq : (box18909_5_gram145_right.bind (run row18909Orientation.signs 12 0xa971a95175a1a195a971a951a195a971a951a19574919051)) = box18909_5_gram147_run0 := by decide +kernel

private theorem box18909_5_gram147_run : box18909_5_gram145_right.bind (run row18909Orientation.signs 12 0xa971a95175a1a195a971a951a195a971a951a19574919051) = box18909_5_gram147_run0 :=
  box18909_5_gram147_run0_eq

private def box18909_5_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram147_run0 0 0 3 9 (-89116408366095) false).map Grid.toRows)
private def box18909_5_gram147_left : Option (Grid 12) := box18909_5_gram147_leftRows.map Grid.ofRows
private theorem box18909_5_gram147_left_eq : splitChild? row18909Orientation.signs box18909_5_gram147_run0 0 0 3 9 (-89116408366095) false = box18909_5_gram147_left := by decide +kernel

private def box18909_5_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram147_run0 0 0 3 9 (-89116408366095) true).map Grid.toRows)
private def box18909_5_gram147_right : Option (Grid 12) := box18909_5_gram147_rightRows.map Grid.ofRows
private theorem box18909_5_gram147_right_eq : splitChild? row18909Orientation.signs box18909_5_gram147_run0 0 0 3 9 (-89116408366095) true = box18909_5_gram147_right := by decide +kernel

private def box18909_5_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram147_left.bind (run row18909Orientation.signs 17 0x2130321021536152653263906052a29172515031a397639753977593659392534391))).map Grid.toRows)
private def box18909_5_gram148_run0 : Option (Grid 12) := box18909_5_gram148_run0Rows.map Grid.ofRows
private theorem box18909_5_gram148_run0_eq : (box18909_5_gram147_left.bind (run row18909Orientation.signs 17 0x2130321021536152653263906052a29172515031a397639753977593659392534391)) = box18909_5_gram148_run0 := by decide +kernel

private theorem box18909_5_gram148_run : box18909_5_gram147_left.bind (run row18909Orientation.signs 17 0x2130321021536152653263906052a29172515031a397639753977593659392534391) = box18909_5_gram148_run0 :=
  box18909_5_gram148_run0_eq

private def box18909_5_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram148_run0 0 0 5 9 (110499533305501) false).map Grid.toRows)
private def box18909_5_gram148_left : Option (Grid 12) := box18909_5_gram148_leftRows.map Grid.ofRows
private theorem box18909_5_gram148_left_eq : splitChild? row18909Orientation.signs box18909_5_gram148_run0 0 0 5 9 (110499533305501) false = box18909_5_gram148_left := by decide +kernel

private def box18909_5_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram148_run0 0 0 5 9 (110499533305501) true).map Grid.toRows)
private def box18909_5_gram148_right : Option (Grid 12) := box18909_5_gram148_rightRows.map Grid.ofRows
private theorem box18909_5_gram148_right_eq : splitChild? row18909Orientation.signs box18909_5_gram148_run0 0 0 5 9 (110499533305501) true = box18909_5_gram148_right := by decide +kernel

private def box18909_5_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram148_left.bind (run row18909Orientation.signs 32 0xa62121306120a610a2103210219692a5a1956194925364726152a0526052653242a160a1a6917691a4916391a971a9514251a031503163902130a2103210a39753974296219692a572a5a195619475937293645392536152a0526052653275a1a971a271a95143519051a0315031639021303210539772a5a495a3956395a1957593729392532153a05276a1549190513210))).map Grid.toRows)
private def box18909_5_gram149_run0 : Option (Grid 12) := box18909_5_gram149_run0Rows.map Grid.ofRows
private theorem box18909_5_gram149_run0_eq : (box18909_5_gram148_left.bind (run row18909Orientation.signs 32 0xa62121306120a610a2103210219692a5a1956194925364726152a0526052653242a160a1a6917691a4916391a971a9514251a031503163902130a2103210a39753974296219692a572a5a195619475937293645392536152a0526052653275a1a971a271a95143519051a0315031639021303210539772a5a495a3956395a1957593729392532153a05276a1549190513210)) = box18909_5_gram149_run0 := by decide +kernel

private def box18909_5_gram149_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram149_run0.bind (run row18909Orientation.signs 32 0xa62121306120a610a2103210219692a5a1956194925364726152a0526052653242a160a1a6917691a4916391a971a9514251a031503163902130a2103210a39753974296219692a572a5a195619475937293))).map Grid.toRows)
private def box18909_5_gram149_run32 : Option (Grid 12) := box18909_5_gram149_run32Rows.map Grid.ofRows
private theorem box18909_5_gram149_run32_eq : (box18909_5_gram149_run0.bind (run row18909Orientation.signs 32 0xa62121306120a610a2103210219692a5a1956194925364726152a0526052653242a160a1a6917691a4916391a971a9514251a031503163902130a2103210a39753974296219692a572a5a195619475937293)) = box18909_5_gram149_run32 := by decide +kernel

private def box18909_5_gram149_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram149_run32.bind (run row18909Orientation.signs 9 0xa62121306120a610a2103210219692a5a195))).map Grid.toRows)
private def box18909_5_gram149_run64 : Option (Grid 12) := box18909_5_gram149_run64Rows.map Grid.ofRows
private theorem box18909_5_gram149_run64_eq : (box18909_5_gram149_run32.bind (run row18909Orientation.signs 9 0xa62121306120a610a2103210219692a5a195)) = box18909_5_gram149_run64 := by decide +kernel

private theorem box18909_5_gram149_run : box18909_5_gram148_left.bind (run row18909Orientation.signs 73 0xa62121306120a610a2103210219692a5a1956194925364726152a0526052653242a160a1a6917691a4916391a971a9514251a031503163902130a2103210a39753974296219692a572a5a195619475937293645392536152a0526052653275a1a971a271a95143519051a0315031639021303210539772a5a495a3956395a1957593729392532153a05276a1549190513210) = box18909_5_gram149_run64 :=
  run_from_eq row18909Orientation.signs 32 41 0xa62121306120a610a2103210219692a5a1956194925364726152a0526052653242a160a1a6917691a4916391a971a9514251a031503163902130a2103210a39753974296219692a572a5a195619475937293645392536152a0526052653275a1a971a271a95143519051a0315031639021303210539772a5a495a3956395a1957593729392532153a05276a1549190513210 box18909_5_gram149_run0_eq (run_from_eq row18909Orientation.signs 32 9 0xa62121306120a610a2103210219692a5a1956194925364726152a0526052653242a160a1a6917691a4916391a971a9514251a031503163902130a2103210a39753974296219692a572a5a195619475937293 box18909_5_gram149_run32_eq (box18909_5_gram149_run64_eq))

def box18909_5_gram149 : Tree 12 := .close 73 0xa62121306120a610a2103210219692a5a1956194925364726152a0526052653242a160a1a6917691a4916391a971a9514251a031503163902130a2103210a39753974296219692a572a5a195619475937293645392536152a0526052653275a1a971a271a95143519051a0315031639021303210539772a5a495a3956395a1957593729392532153a05276a1549190513210
private theorem box18909_5_gram149_checked : box18909_5_gram149.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram148_left = true :=
  Tree.checkToFrom_close_eq box18909_5_gram149_run (by decide +kernel)

private def box18909_5_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram148_right.bind (run row18909Orientation.signs 9 0x10a3a352a052a231a031a397a195a052a951))).map Grid.toRows)
private def box18909_5_gram150_run0 : Option (Grid 12) := box18909_5_gram150_run0Rows.map Grid.ofRows
private theorem box18909_5_gram150_run0_eq : (box18909_5_gram148_right.bind (run row18909Orientation.signs 9 0x10a3a352a052a231a031a397a195a052a951)) = box18909_5_gram150_run0 := by decide +kernel

private theorem box18909_5_gram150_run : box18909_5_gram148_right.bind (run row18909Orientation.signs 9 0x10a3a352a052a231a031a397a195a052a951) = box18909_5_gram150_run0 :=
  box18909_5_gram150_run0_eq

def box18909_5_gram150 : Tree 12 := .close 9 0x10a3a352a052a231a031a397a195a052a951
private theorem box18909_5_gram150_checked : box18909_5_gram150.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram148_right = true :=
  Tree.checkToFrom_close_eq box18909_5_gram150_run (by decide +kernel)

def box18909_5_gram148 : Tree 12 := .split 17 0x2130321021536152653263906052a29172515031a397639753977593659392534391 5 9 (110499533305501) box18909_5_gram149 box18909_5_gram150
private theorem box18909_5_gram148_checked : box18909_5_gram148.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram147_left = true :=
  Tree.checkToFrom_split_eq box18909_5_gram148_run box18909_5_gram148_left_eq box18909_5_gram148_right_eq box18909_5_gram149_checked box18909_5_gram150_checked

private def box18909_5_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram147_right.bind (run row18909Orientation.signs 8 0x61526532a97163906593719390316390))).map Grid.toRows)
private def box18909_5_gram151_run0 : Option (Grid 12) := box18909_5_gram151_run0Rows.map Grid.ofRows
private theorem box18909_5_gram151_run0_eq : (box18909_5_gram147_right.bind (run row18909Orientation.signs 8 0x61526532a97163906593719390316390)) = box18909_5_gram151_run0 := by decide +kernel

private theorem box18909_5_gram151_run : box18909_5_gram147_right.bind (run row18909Orientation.signs 8 0x61526532a97163906593719390316390) = box18909_5_gram151_run0 :=
  box18909_5_gram151_run0_eq

private def box18909_5_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram151_run0 0 0 5 9 (110499533305501) false).map Grid.toRows)
private def box18909_5_gram151_left : Option (Grid 12) := box18909_5_gram151_leftRows.map Grid.ofRows
private theorem box18909_5_gram151_left_eq : splitChild? row18909Orientation.signs box18909_5_gram151_run0 0 0 5 9 (110499533305501) false = box18909_5_gram151_left := by decide +kernel

private def box18909_5_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram151_run0 0 0 5 9 (110499533305501) true).map Grid.toRows)
private def box18909_5_gram151_right : Option (Grid 12) := box18909_5_gram151_rightRows.map Grid.ofRows
private theorem box18909_5_gram151_right_eq : splitChild? row18909Orientation.signs box18909_5_gram151_run0 0 0 5 9 (110499533305501) true = box18909_5_gram151_right := by decide +kernel

private def box18909_5_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram151_left.bind (run row18909Orientation.signs 32 0x6194539764757593215361526052653275a17691a971905150212130321063954395a1952153615265322130321053976395215375a1a971a951a2515397a19576a175a1a691a971a9516390a495a19554919051))).map Grid.toRows)
private def box18909_5_gram152_run0 : Option (Grid 12) := box18909_5_gram152_run0Rows.map Grid.ofRows
private theorem box18909_5_gram152_run0_eq : (box18909_5_gram151_left.bind (run row18909Orientation.signs 32 0x6194539764757593215361526052653275a17691a971905150212130321063954395a1952153615265322130321053976395215375a1a971a951a2515397a19576a175a1a691a971a9516390a495a19554919051)) = box18909_5_gram152_run0 := by decide +kernel

private def box18909_5_gram152_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram152_run0.bind (run row18909Orientation.signs 10 0x6194539764757593215361526052653275a17691))).map Grid.toRows)
private def box18909_5_gram152_run32 : Option (Grid 12) := box18909_5_gram152_run32Rows.map Grid.ofRows
private theorem box18909_5_gram152_run32_eq : (box18909_5_gram152_run0.bind (run row18909Orientation.signs 10 0x6194539764757593215361526052653275a17691)) = box18909_5_gram152_run32 := by decide +kernel

private theorem box18909_5_gram152_run : box18909_5_gram151_left.bind (run row18909Orientation.signs 42 0x6194539764757593215361526052653275a17691a971905150212130321063954395a1952153615265322130321053976395215375a1a971a951a2515397a19576a175a1a691a971a9516390a495a19554919051) = box18909_5_gram152_run32 :=
  run_from_eq row18909Orientation.signs 32 10 0x6194539764757593215361526052653275a17691a971905150212130321063954395a1952153615265322130321053976395215375a1a971a951a2515397a19576a175a1a691a971a9516390a495a19554919051 box18909_5_gram152_run0_eq (box18909_5_gram152_run32_eq)

private def box18909_5_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram152_run32 0 0 1 9 (65645488440909) false).map Grid.toRows)
private def box18909_5_gram152_left : Option (Grid 12) := box18909_5_gram152_leftRows.map Grid.ofRows
private theorem box18909_5_gram152_left_eq : splitChild? row18909Orientation.signs box18909_5_gram152_run32 0 0 1 9 (65645488440909) false = box18909_5_gram152_left := by decide +kernel

private def box18909_5_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram152_run32 0 0 1 9 (65645488440909) true).map Grid.toRows)
private def box18909_5_gram152_right : Option (Grid 12) := box18909_5_gram152_rightRows.map Grid.ofRows
private theorem box18909_5_gram152_right_eq : splitChild? row18909Orientation.signs box18909_5_gram152_run32 0 0 1 9 (65645488440909) true = box18909_5_gram152_right := by decide +kernel

private def box18909_5_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram152_left.bind (run row18909Orientation.signs 9 0x3120219692a5619464a1a691a491a971a951))).map Grid.toRows)
private def box18909_5_gram153_run0 : Option (Grid 12) := box18909_5_gram153_run0Rows.map Grid.ofRows
private theorem box18909_5_gram153_run0_eq : (box18909_5_gram152_left.bind (run row18909Orientation.signs 9 0x3120219692a5619464a1a691a491a971a951)) = box18909_5_gram153_run0 := by decide +kernel

private theorem box18909_5_gram153_run : box18909_5_gram152_left.bind (run row18909Orientation.signs 9 0x3120219692a5619464a1a691a491a971a951) = box18909_5_gram153_run0 :=
  box18909_5_gram153_run0_eq

def box18909_5_gram153 : Tree 12 := .close 9 0x3120219692a5619464a1a691a491a971a951
private theorem box18909_5_gram153_checked : box18909_5_gram153.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram152_left = true :=
  Tree.checkToFrom_close_eq box18909_5_gram153_run (by decide +kernel)

private def box18909_5_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram152_right.bind (run row18909Orientation.signs 26 0x514254325341324142314321213032104296219692a564756194645361526532769174915491639153914391a951639021303210))).map Grid.toRows)
private def box18909_5_gram154_run0 : Option (Grid 12) := box18909_5_gram154_run0Rows.map Grid.ofRows
private theorem box18909_5_gram154_run0_eq : (box18909_5_gram152_right.bind (run row18909Orientation.signs 26 0x514254325341324142314321213032104296219692a564756194645361526532769174915491639153914391a951639021303210)) = box18909_5_gram154_run0 := by decide +kernel

private theorem box18909_5_gram154_run : box18909_5_gram152_right.bind (run row18909Orientation.signs 26 0x514254325341324142314321213032104296219692a564756194645361526532769174915491639153914391a951639021303210) = box18909_5_gram154_run0 :=
  box18909_5_gram154_run0_eq

def box18909_5_gram154 : Tree 12 := .close 26 0x514254325341324142314321213032104296219692a564756194645361526532769174915491639153914391a951639021303210
private theorem box18909_5_gram154_checked : box18909_5_gram154.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram152_right = true :=
  Tree.checkToFrom_close_eq box18909_5_gram154_run (by decide +kernel)

def box18909_5_gram152 : Tree 12 := .split 42 0x6194539764757593215361526052653275a17691a971905150212130321063954395a1952153615265322130321053976395215375a1a971a951a2515397a19576a175a1a691a971a9516390a495a19554919051 1 9 (65645488440909) box18909_5_gram153 box18909_5_gram154
private theorem box18909_5_gram152_checked : box18909_5_gram152.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram151_left = true :=
  Tree.checkToFrom_split_eq box18909_5_gram152_run box18909_5_gram152_left_eq box18909_5_gram152_right_eq box18909_5_gram153_checked box18909_5_gram154_checked

private def box18909_5_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram151_right.bind (run row18909Orientation.signs 32 0xa210219692a591a5a19561946152a052653264a163a1a691a491a391a291a951a931a03121303210a39792a591a5a1956194219364536152a052653254a143a1a491a951a451a9316390a39792a5a49563954395a1955491a291a95192519051))).map Grid.toRows)
private def box18909_5_gram155_run0 : Option (Grid 12) := box18909_5_gram155_run0Rows.map Grid.ofRows
private theorem box18909_5_gram155_run0_eq : (box18909_5_gram151_right.bind (run row18909Orientation.signs 32 0xa210219692a591a5a19561946152a052653264a163a1a691a491a391a291a951a931a03121303210a39792a591a5a1956194219364536152a052653254a143a1a491a951a451a9316390a39792a5a49563954395a1955491a291a95192519051)) = box18909_5_gram155_run0 := by decide +kernel

private def box18909_5_gram155_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram155_run0.bind (run row18909Orientation.signs 16 0xa210219692a591a5a19561946152a052653264a163a1a691a491a391a291a951))).map Grid.toRows)
private def box18909_5_gram155_run32 : Option (Grid 12) := box18909_5_gram155_run32Rows.map Grid.ofRows
private theorem box18909_5_gram155_run32_eq : (box18909_5_gram155_run0.bind (run row18909Orientation.signs 16 0xa210219692a591a5a19561946152a052653264a163a1a691a491a391a291a951)) = box18909_5_gram155_run32 := by decide +kernel

private theorem box18909_5_gram155_run : box18909_5_gram151_right.bind (run row18909Orientation.signs 48 0xa210219692a591a5a19561946152a052653264a163a1a691a491a391a291a951a931a03121303210a39792a591a5a1956194219364536152a052653254a143a1a491a951a451a9316390a39792a5a49563954395a1955491a291a95192519051) = box18909_5_gram155_run32 :=
  run_from_eq row18909Orientation.signs 32 16 0xa210219692a591a5a19561946152a052653264a163a1a691a491a391a291a951a931a03121303210a39792a591a5a1956194219364536152a052653254a143a1a491a951a451a9316390a39792a5a49563954395a1955491a291a95192519051 box18909_5_gram155_run0_eq (box18909_5_gram155_run32_eq)

def box18909_5_gram155 : Tree 12 := .close 48 0xa210219692a591a5a19561946152a052653264a163a1a691a491a391a291a951a931a03121303210a39792a591a5a1956194219364536152a052653254a143a1a491a951a451a9316390a39792a5a49563954395a1955491a291a95192519051
private theorem box18909_5_gram155_checked : box18909_5_gram155.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram151_right = true :=
  Tree.checkToFrom_close_eq box18909_5_gram155_run (by decide +kernel)

def box18909_5_gram151 : Tree 12 := .split 8 0x61526532a97163906593719390316390 5 9 (110499533305501) box18909_5_gram152 box18909_5_gram155
private theorem box18909_5_gram151_checked : box18909_5_gram151.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram147_right = true :=
  Tree.checkToFrom_split_eq box18909_5_gram151_run box18909_5_gram151_left_eq box18909_5_gram151_right_eq box18909_5_gram152_checked box18909_5_gram155_checked

def box18909_5_gram147 : Tree 12 := .split 12 0xa971a95175a1a195a971a951a195a971a951a19574919051 3 9 (-89116408366095) box18909_5_gram148 box18909_5_gram151
private theorem box18909_5_gram147_checked : box18909_5_gram147.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram145_right = true :=
  Tree.checkToFrom_split_eq box18909_5_gram147_run box18909_5_gram147_left_eq box18909_5_gram147_right_eq box18909_5_gram148_checked box18909_5_gram151_checked

def box18909_5_gram145 : Tree 12 := .split 5 0xa195a971a195a971a195 1 9 (50091510373168) box18909_5_gram146 box18909_5_gram147
private theorem box18909_5_gram145_checked : box18909_5_gram145.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram129_right = true :=
  Tree.checkToFrom_split_eq box18909_5_gram145_run box18909_5_gram145_left_eq box18909_5_gram145_right_eq box18909_5_gram146_checked box18909_5_gram147_checked

def box18909_5_gram129 : Tree 12 := .split 1 0x6397 5 9 (92181634401681) box18909_5_gram130 box18909_5_gram145
theorem box18909_5_gram129_checked : box18909_5_gram129.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram128_left = true :=
  Tree.checkToFrom_split_eq box18909_5_gram129_run box18909_5_gram129_left_eq box18909_5_gram129_right_eq box18909_5_gram130_checked box18909_5_gram145_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
