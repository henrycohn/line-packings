module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box15.Bounds

/-! # Gram checks for row 21998 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box21998_15_gram58_run : box21998_15_gram48_right.bind (run row21998Orientation.signs 0 0x0) = box21998_15_gram48_right :=
  run_from_zero row21998Orientation.signs 0 box21998_15_gram48_right

private def box21998_15_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_15_gram48_right 0 0 0 8 (176709175010836) false).map Grid.toRows)
private def box21998_15_gram58_left : Option (Grid 12) := box21998_15_gram58_leftRows.map Grid.ofRows
private theorem box21998_15_gram58_left_eq : splitChild? row21998Orientation.signs box21998_15_gram48_right 0 0 0 8 (176709175010836) false = box21998_15_gram58_left := by decide +kernel

private def box21998_15_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_15_gram48_right 0 0 0 8 (176709175010836) true).map Grid.toRows)
private def box21998_15_gram58_right : Option (Grid 12) := box21998_15_gram58_rightRows.map Grid.ofRows
private theorem box21998_15_gram58_right_eq : splitChild? row21998Orientation.signs box21998_15_gram48_right 0 0 0 8 (176709175010836) true = box21998_15_gram58_right := by decide +kernel

private def box21998_15_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_15_gram58_left.bind (run row21998Orientation.signs 32 0x4091946040919460409194604091946040918690946060524091946065926052951092102185b25365929281852153215021769097809130951092102185b0939183908365827082325185318521502121808130))).map Grid.toRows)
private def box21998_15_gram59_run0 : Option (Grid 12) := box21998_15_gram59_run0Rows.map Grid.ofRows
private theorem box21998_15_gram59_run0_eq : (box21998_15_gram58_left.bind (run row21998Orientation.signs 32 0x4091946040919460409194604091946040918690946060524091946065926052951092102185b25365929281852153215021769097809130951092102185b0939183908365827082325185318521502121808130)) = box21998_15_gram59_run0 := by decide +kernel

private def box21998_15_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_15_gram59_run0.bind (run row21998Orientation.signs 10 0x4091946040919460409194604091946040918690))).map Grid.toRows)
private def box21998_15_gram59_run32 : Option (Grid 12) := box21998_15_gram59_run32Rows.map Grid.ofRows
private theorem box21998_15_gram59_run32_eq : (box21998_15_gram59_run0.bind (run row21998Orientation.signs 10 0x4091946040919460409194604091946040918690)) = box21998_15_gram59_run32 := by decide +kernel

private theorem box21998_15_gram59_run : box21998_15_gram58_left.bind (run row21998Orientation.signs 42 0x4091946040919460409194604091946040918690946060524091946065926052951092102185b25365929281852153215021769097809130951092102185b0939183908365827082325185318521502121808130) = box21998_15_gram59_run32 :=
  run_from_eq row21998Orientation.signs 32 10 0x4091946040919460409194604091946040918690946060524091946065926052951092102185b25365929281852153215021769097809130951092102185b0939183908365827082325185318521502121808130 box21998_15_gram59_run0_eq (box21998_15_gram59_run32_eq)

private def box21998_15_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_15_gram59_run32 0 0 2 8 (106116141637369) false).map Grid.toRows)
private def box21998_15_gram59_left : Option (Grid 12) := box21998_15_gram59_leftRows.map Grid.ofRows
private theorem box21998_15_gram59_left_eq : splitChild? row21998Orientation.signs box21998_15_gram59_run32 0 0 2 8 (106116141637369) false = box21998_15_gram59_left := by decide +kernel

private def box21998_15_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_15_gram59_run32 0 0 2 8 (106116141637369) true).map Grid.toRows)
private def box21998_15_gram59_right : Option (Grid 12) := box21998_15_gram59_rightRows.map Grid.ofRows
private theorem box21998_15_gram59_right_eq : splitChild? row21998Orientation.signs box21998_15_gram59_run32 0 0 2 8 (106116141637369) true = box21998_15_gram59_right := by decide +kernel

private def box21998_15_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_15_gram59_left.bind (run row21998Orientation.signs 32 0x4093409143515470946074ba6072b73240915471b49074907190946074bab25376827382b7327532409197815481b05153218690b490849094603210b19873857185218573826072b832b1324091b05185215321719094603210b198218576827082b8324091852194608520))).map Grid.toRows)
private def box21998_15_gram60_run0 : Option (Grid 12) := box21998_15_gram60_run0Rows.map Grid.ofRows
private theorem box21998_15_gram60_run0_eq : (box21998_15_gram59_left.bind (run row21998Orientation.signs 32 0x4093409143515470946074ba6072b73240915471b49074907190946074bab25376827382b7327532409197815481b05153218690b490849094603210b19873857185218573826072b832b1324091b05185215321719094603210b198218576827082b8324091852194608520)) = box21998_15_gram60_run0 := by decide +kernel

private def box21998_15_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_15_gram60_run0.bind (run row21998Orientation.signs 22 0x4093409143515470946074ba6072b73240915471b49074907190946074bab25376827382b732753240919781))).map Grid.toRows)
private def box21998_15_gram60_run32 : Option (Grid 12) := box21998_15_gram60_run32Rows.map Grid.ofRows
private theorem box21998_15_gram60_run32_eq : (box21998_15_gram60_run0.bind (run row21998Orientation.signs 22 0x4093409143515470946074ba6072b73240915471b49074907190946074bab25376827382b732753240919781)) = box21998_15_gram60_run32 := by decide +kernel

private theorem box21998_15_gram60_run : box21998_15_gram59_left.bind (run row21998Orientation.signs 54 0x4093409143515470946074ba6072b73240915471b49074907190946074bab25376827382b7327532409197815481b05153218690b490849094603210b19873857185218573826072b832b1324091b05185215321719094603210b198218576827082b8324091852194608520) = box21998_15_gram60_run32 :=
  run_from_eq row21998Orientation.signs 32 22 0x4093409143515470946074ba6072b73240915471b49074907190946074bab25376827382b7327532409197815481b05153218690b490849094603210b19873857185218573826072b832b1324091b05185215321719094603210b198218576827082b8324091852194608520 box21998_15_gram60_run0_eq (box21998_15_gram60_run32_eq)

def box21998_15_gram60 : Tree 12 := .close 54 0x4093409143515470946074ba6072b73240915471b49074907190946074bab25376827382b7327532409197815481b05153218690b490849094603210b19873857185218573826072b832b1324091b05185215321719094603210b198218576827082b8324091852194608520
private theorem box21998_15_gram60_checked : box21998_15_gram60.checkToFrom row21998Orientation.signs (fun _ => false) box21998_15_gram59_left = true :=
  Tree.checkToFrom_close_eq box21998_15_gram60_run (by decide +kernel)

private def box21998_15_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_15_gram59_right.bind (run row21998Orientation.signs 9 0x815353828152853232518531532121808120))).map Grid.toRows)
private def box21998_15_gram61_run0 : Option (Grid 12) := box21998_15_gram61_run0Rows.map Grid.ofRows
private theorem box21998_15_gram61_run0_eq : (box21998_15_gram59_right.bind (run row21998Orientation.signs 9 0x815353828152853232518531532121808120)) = box21998_15_gram61_run0 := by decide +kernel

private theorem box21998_15_gram61_run : box21998_15_gram59_right.bind (run row21998Orientation.signs 9 0x815353828152853232518531532121808120) = box21998_15_gram61_run0 :=
  box21998_15_gram61_run0_eq

def box21998_15_gram61 : Tree 12 := .close 9 0x815353828152853232518531532121808120
private theorem box21998_15_gram61_checked : box21998_15_gram61.checkToFrom row21998Orientation.signs (fun _ => false) box21998_15_gram59_right = true :=
  Tree.checkToFrom_close_eq box21998_15_gram61_run (by decide +kernel)

def box21998_15_gram59 : Tree 12 := .split 42 0x4091946040919460409194604091946040918690946060524091946065926052951092102185b25365929281852153215021769097809130951092102185b0939183908365827082325185318521502121808130 2 8 (106116141637369) box21998_15_gram60 box21998_15_gram61
private theorem box21998_15_gram59_checked : box21998_15_gram59.checkToFrom row21998Orientation.signs (fun _ => false) box21998_15_gram58_left = true :=
  Tree.checkToFrom_split_eq box21998_15_gram59_run box21998_15_gram59_left_eq box21998_15_gram59_right_eq box21998_15_gram60_checked box21998_15_gram61_checked

private def box21998_15_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_15_gram58_right.bind (run row21998Orientation.signs 14 0x76917190978161909130a08771859083718270828521218081308520))).map Grid.toRows)
private def box21998_15_gram62_run0 : Option (Grid 12) := box21998_15_gram62_run0Rows.map Grid.ofRows
private theorem box21998_15_gram62_run0_eq : (box21998_15_gram58_right.bind (run row21998Orientation.signs 14 0x76917190978161909130a08771859083718270828521218081308520)) = box21998_15_gram62_run0 := by decide +kernel

private theorem box21998_15_gram62_run : box21998_15_gram58_right.bind (run row21998Orientation.signs 14 0x76917190978161909130a08771859083718270828521218081308520) = box21998_15_gram62_run0 :=
  box21998_15_gram62_run0_eq

private def box21998_15_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_15_gram62_run0 0 0 2 8 (106116141637369) false).map Grid.toRows)
private def box21998_15_gram62_left : Option (Grid 12) := box21998_15_gram62_leftRows.map Grid.ofRows
private theorem box21998_15_gram62_left_eq : splitChild? row21998Orientation.signs box21998_15_gram62_run0 0 0 2 8 (106116141637369) false = box21998_15_gram62_left := by decide +kernel

private def box21998_15_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_15_gram62_run0 0 0 2 8 (106116141637369) true).map Grid.toRows)
private def box21998_15_gram62_right : Option (Grid 12) := box21998_15_gram62_rightRows.map Grid.ofRows
private theorem box21998_15_gram62_right_eq : splitChild? row21998Orientation.signs box21998_15_gram62_run0 0 0 2 8 (106116141637369) true = box21998_15_gram62_right := by decide +kernel

private def box21998_15_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_15_gram62_left.bind (run row21998Orientation.signs 28 0x607240919460768240918690946060724091946076824091b05186909460b1986072b8322185b25376828691537171907382708232808520))).map Grid.toRows)
private def box21998_15_gram63_run0 : Option (Grid 12) := box21998_15_gram63_run0Rows.map Grid.ofRows
private theorem box21998_15_gram63_run0_eq : (box21998_15_gram62_left.bind (run row21998Orientation.signs 28 0x607240919460768240918690946060724091946076824091b05186909460b1986072b8322185b25376828691537171907382708232808520)) = box21998_15_gram63_run0 := by decide +kernel

private theorem box21998_15_gram63_run : box21998_15_gram62_left.bind (run row21998Orientation.signs 28 0x607240919460768240918690946060724091946076824091b05186909460b1986072b8322185b25376828691537171907382708232808520) = box21998_15_gram63_run0 :=
  box21998_15_gram63_run0_eq

private def box21998_15_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_15_gram63_run0 0 0 0 8 (182207455450603) false).map Grid.toRows)
private def box21998_15_gram63_left : Option (Grid 12) := box21998_15_gram63_leftRows.map Grid.ofRows
private theorem box21998_15_gram63_left_eq : splitChild? row21998Orientation.signs box21998_15_gram63_run0 0 0 0 8 (182207455450603) false = box21998_15_gram63_left := by decide +kernel

private def box21998_15_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_15_gram63_run0 0 0 0 8 (182207455450603) true).map Grid.toRows)
private def box21998_15_gram63_right : Option (Grid 12) := box21998_15_gram63_rightRows.map Grid.ofRows
private theorem box21998_15_gram63_right_eq : splitChild? row21998Orientation.signs box21998_15_gram63_run0 0 0 0 8 (182207455450603) true = box21998_15_gram63_right := by decide +kernel

private def box21998_15_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_15_gram63_left.bind (run row21998Orientation.signs 29 0x764074ba76826072b73240918690b490749094609130321073852185b0939083b253768273827082409185215321869032802180946081308520))).map Grid.toRows)
private def box21998_15_gram64_run0 : Option (Grid 12) := box21998_15_gram64_run0Rows.map Grid.ofRows
private theorem box21998_15_gram64_run0_eq : (box21998_15_gram63_left.bind (run row21998Orientation.signs 29 0x764074ba76826072b73240918690b490749094609130321073852185b0939083b253768273827082409185215321869032802180946081308520)) = box21998_15_gram64_run0 := by decide +kernel

private theorem box21998_15_gram64_run : box21998_15_gram63_left.bind (run row21998Orientation.signs 29 0x764074ba76826072b73240918690b490749094609130321073852185b0939083b253768273827082409185215321869032802180946081308520) = box21998_15_gram64_run0 :=
  box21998_15_gram64_run0_eq

def box21998_15_gram64 : Tree 12 := .close 29 0x764074ba76826072b73240918690b490749094609130321073852185b0939083b253768273827082409185215321869032802180946081308520
private theorem box21998_15_gram64_checked : box21998_15_gram64.checkToFrom row21998Orientation.signs (fun _ => false) box21998_15_gram63_left = true :=
  Tree.checkToFrom_close_eq box21998_15_gram64_run (by decide +kernel)

private def box21998_15_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_15_gram63_right.bind (run row21998Orientation.signs 19 0x74bab490749094606072b73240919781b0519130b1989183908373827082b832328094608130))).map Grid.toRows)
private def box21998_15_gram65_run0 : Option (Grid 12) := box21998_15_gram65_run0Rows.map Grid.ofRows
private theorem box21998_15_gram65_run0_eq : (box21998_15_gram63_right.bind (run row21998Orientation.signs 19 0x74bab490749094606072b73240919781b0519130b1989183908373827082b832328094608130)) = box21998_15_gram65_run0 := by decide +kernel

private theorem box21998_15_gram65_run : box21998_15_gram63_right.bind (run row21998Orientation.signs 19 0x74bab490749094606072b73240919781b0519130b1989183908373827082b832328094608130) = box21998_15_gram65_run0 :=
  box21998_15_gram65_run0_eq

def box21998_15_gram65 : Tree 12 := .close 19 0x74bab490749094606072b73240919781b0519130b1989183908373827082b832328094608130
private theorem box21998_15_gram65_checked : box21998_15_gram65.checkToFrom row21998Orientation.signs (fun _ => false) box21998_15_gram63_right = true :=
  Tree.checkToFrom_close_eq box21998_15_gram65_run (by decide +kernel)

def box21998_15_gram63 : Tree 12 := .split 28 0x607240919460768240918690946060724091946076824091b05186909460b1986072b8322185b25376828691537171907382708232808520 0 8 (182207455450603) box21998_15_gram64 box21998_15_gram65
private theorem box21998_15_gram63_checked : box21998_15_gram63.checkToFrom row21998Orientation.signs (fun _ => false) box21998_15_gram62_left = true :=
  Tree.checkToFrom_split_eq box21998_15_gram63_run box21998_15_gram63_left_eq box21998_15_gram63_right_eq box21998_15_gram64_checked box21998_15_gram65_checked

private def box21998_15_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_15_gram62_right.bind (run row21998Orientation.signs 32 0x60724091946076824091a94186909460a1976072a941a1977682a9418690946060727682869071906072b1987682b8327691978171852185b2537182708285215321328021808520))).map Grid.toRows)
private def box21998_15_gram66_run0 : Option (Grid 12) := box21998_15_gram66_run0Rows.map Grid.ofRows
private theorem box21998_15_gram66_run0_eq : (box21998_15_gram62_right.bind (run row21998Orientation.signs 32 0x60724091946076824091a94186909460a1976072a941a1977682a9418690946060727682869071906072b1987682b8327691978171852185b2537182708285215321328021808520)) = box21998_15_gram66_run0 := by decide +kernel

private def box21998_15_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_15_gram66_run0.bind (run row21998Orientation.signs 4 0x6072409194607682))).map Grid.toRows)
private def box21998_15_gram66_run32 : Option (Grid 12) := box21998_15_gram66_run32Rows.map Grid.ofRows
private theorem box21998_15_gram66_run32_eq : (box21998_15_gram66_run0.bind (run row21998Orientation.signs 4 0x6072409194607682)) = box21998_15_gram66_run32 := by decide +kernel

private theorem box21998_15_gram66_run : box21998_15_gram62_right.bind (run row21998Orientation.signs 36 0x60724091946076824091a94186909460a1976072a941a1977682a9418690946060727682869071906072b1987682b8327691978171852185b2537182708285215321328021808520) = box21998_15_gram66_run32 :=
  run_from_eq row21998Orientation.signs 32 4 0x60724091946076824091a94186909460a1976072a941a1977682a9418690946060727682869071906072b1987682b8327691978171852185b2537182708285215321328021808520 box21998_15_gram66_run0_eq (box21998_15_gram66_run32_eq)

private def box21998_15_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_15_gram66_run32 0 0 0 8 (182207455450603) false).map Grid.toRows)
private def box21998_15_gram66_left : Option (Grid 12) := box21998_15_gram66_leftRows.map Grid.ofRows
private theorem box21998_15_gram66_left_eq : splitChild? row21998Orientation.signs box21998_15_gram66_run32 0 0 0 8 (182207455450603) false = box21998_15_gram66_left := by decide +kernel

private def box21998_15_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_15_gram66_run32 0 0 0 8 (182207455450603) true).map Grid.toRows)
private def box21998_15_gram66_right : Option (Grid 12) := box21998_15_gram66_rightRows.map Grid.ofRows
private theorem box21998_15_gram66_right_eq : splitChild? row21998Orientation.signs box21998_15_gram66_run32 0 0 0 8 (182207455450603) true = box21998_15_gram66_right := by decide +kernel

private def box21998_15_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_15_gram66_left.bind (run row21998Orientation.signs 8 0x82318120218585323251218081308520))).map Grid.toRows)
private def box21998_15_gram67_run0 : Option (Grid 12) := box21998_15_gram67_run0Rows.map Grid.ofRows
private theorem box21998_15_gram67_run0_eq : (box21998_15_gram66_left.bind (run row21998Orientation.signs 8 0x82318120218585323251218081308520)) = box21998_15_gram67_run0 := by decide +kernel

private theorem box21998_15_gram67_run : box21998_15_gram66_left.bind (run row21998Orientation.signs 8 0x82318120218585323251218081308520) = box21998_15_gram67_run0 :=
  box21998_15_gram67_run0_eq

def box21998_15_gram67 : Tree 12 := .close 8 0x82318120218585323251218081308520
private theorem box21998_15_gram67_checked : box21998_15_gram67.checkToFrom row21998Orientation.signs (fun _ => false) box21998_15_gram66_left = true :=
  Tree.checkToFrom_close_eq box21998_15_gram67_run (by decide +kernel)

private def box21998_15_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_15_gram66_right.bind (run row21998Orientation.signs 32 0xb0a4a094b054a054409154818471a9b094b0b4a0b4907490946074baa5b9a0b9a097b094b0546072b732849140915481a9b0b4a0b4909460a9409510a097b253768273826072849140919781b051a9b0869071909460a940b198a0977385718576826072753240919781b851b051852153215021a9b08690719094603210b198a097718521857682738260727532869140919781b851b051a941852171906190946091303210b198a197718521859183908376827382708240919781b8513251852186902180946081308520))).map Grid.toRows)
private def box21998_15_gram68_run0 : Option (Grid 12) := box21998_15_gram68_run0Rows.map Grid.ofRows
private theorem box21998_15_gram68_run0_eq : (box21998_15_gram66_right.bind (run row21998Orientation.signs 32 0xb0a4a094b054a054409154818471a9b094b0b4a0b4907490946074baa5b9a0b9a097b094b0546072b732849140915481a9b0b4a0b4909460a9409510a097b253768273826072849140919781b051a9b0869071909460a940b198a0977385718576826072753240919781b851b051852153215021a9b08690719094603210b198a097718521857682738260727532869140919781b851b051a941852171906190946091303210b198a197718521859183908376827382708240919781b8513251852186902180946081308520)) = box21998_15_gram68_run0 := by decide +kernel

private def box21998_15_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_15_gram68_run0.bind (run row21998Orientation.signs 32 0xb0a4a094b054a054409154818471a9b094b0b4a0b4907490946074baa5b9a0b9a097b094b0546072b732849140915481a9b0b4a0b4909460a9409510a097b253768273826072849140919781b051a9b0869071909460a940b198a0977385718576826072753240919781b851b051852153215021a9b08690719094603210b198a09771852185768273826072))).map Grid.toRows)
private def box21998_15_gram68_run32 : Option (Grid 12) := box21998_15_gram68_run32Rows.map Grid.ofRows
private theorem box21998_15_gram68_run32_eq : (box21998_15_gram68_run0.bind (run row21998Orientation.signs 32 0xb0a4a094b054a054409154818471a9b094b0b4a0b4907490946074baa5b9a0b9a097b094b0546072b732849140915481a9b0b4a0b4909460a9409510a097b253768273826072849140919781b051a9b0869071909460a940b198a0977385718576826072753240919781b851b051852153215021a9b08690719094603210b198a09771852185768273826072)) = box21998_15_gram68_run32 := by decide +kernel

private def box21998_15_gram68_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_15_gram68_run32.bind (run row21998Orientation.signs 32 0xb0a4a094b054a054409154818471a9b094b0b4a0b4907490946074baa5b9a0b9a097b094b0546072b732849140915481a9b0b4a0b4909460a9409510a097b253768273826072849140919781))).map Grid.toRows)
private def box21998_15_gram68_run64 : Option (Grid 12) := box21998_15_gram68_run64Rows.map Grid.ofRows
private theorem box21998_15_gram68_run64_eq : (box21998_15_gram68_run32.bind (run row21998Orientation.signs 32 0xb0a4a094b054a054409154818471a9b094b0b4a0b4907490946074baa5b9a0b9a097b094b0546072b732849140915481a9b0b4a0b4909460a9409510a097b253768273826072849140919781)) = box21998_15_gram68_run64 := by decide +kernel

private def box21998_15_gram68_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_15_gram68_run64.bind (run row21998Orientation.signs 6 0xb0a4a094b054a05440915481))).map Grid.toRows)
private def box21998_15_gram68_run96 : Option (Grid 12) := box21998_15_gram68_run96Rows.map Grid.ofRows
private theorem box21998_15_gram68_run96_eq : (box21998_15_gram68_run64.bind (run row21998Orientation.signs 6 0xb0a4a094b054a05440915481)) = box21998_15_gram68_run96 := by decide +kernel

private theorem box21998_15_gram68_run : box21998_15_gram66_right.bind (run row21998Orientation.signs 102 0xb0a4a094b054a054409154818471a9b094b0b4a0b4907490946074baa5b9a0b9a097b094b0546072b732849140915481a9b0b4a0b4909460a9409510a097b253768273826072849140919781b051a9b0869071909460a940b198a0977385718576826072753240919781b851b051852153215021a9b08690719094603210b198a097718521857682738260727532869140919781b851b051a941852171906190946091303210b198a197718521859183908376827382708240919781b8513251852186902180946081308520) = box21998_15_gram68_run96 :=
  run_from_eq row21998Orientation.signs 32 70 0xb0a4a094b054a054409154818471a9b094b0b4a0b4907490946074baa5b9a0b9a097b094b0546072b732849140915481a9b0b4a0b4909460a9409510a097b253768273826072849140919781b051a9b0869071909460a940b198a0977385718576826072753240919781b851b051852153215021a9b08690719094603210b198a097718521857682738260727532869140919781b851b051a941852171906190946091303210b198a197718521859183908376827382708240919781b8513251852186902180946081308520 box21998_15_gram68_run0_eq (run_from_eq row21998Orientation.signs 32 38 0xb0a4a094b054a054409154818471a9b094b0b4a0b4907490946074baa5b9a0b9a097b094b0546072b732849140915481a9b0b4a0b4909460a9409510a097b253768273826072849140919781b051a9b0869071909460a940b198a0977385718576826072753240919781b851b051852153215021a9b08690719094603210b198a09771852185768273826072 box21998_15_gram68_run32_eq (run_from_eq row21998Orientation.signs 32 6 0xb0a4a094b054a054409154818471a9b094b0b4a0b4907490946074baa5b9a0b9a097b094b0546072b732849140915481a9b0b4a0b4909460a9409510a097b253768273826072849140919781 box21998_15_gram68_run64_eq (box21998_15_gram68_run96_eq)))

def box21998_15_gram68 : Tree 12 := .close 102 0xb0a4a094b054a054409154818471a9b094b0b4a0b4907490946074baa5b9a0b9a097b094b0546072b732849140915481a9b0b4a0b4909460a9409510a097b253768273826072849140919781b051a9b0869071909460a940b198a0977385718576826072753240919781b851b051852153215021a9b08690719094603210b198a097718521857682738260727532869140919781b851b051a941852171906190946091303210b198a197718521859183908376827382708240919781b8513251852186902180946081308520
private theorem box21998_15_gram68_checked : box21998_15_gram68.checkToFrom row21998Orientation.signs (fun _ => false) box21998_15_gram66_right = true :=
  Tree.checkToFrom_close_eq box21998_15_gram68_run (by decide +kernel)

def box21998_15_gram66 : Tree 12 := .split 36 0x60724091946076824091a94186909460a1976072a941a1977682a9418690946060727682869071906072b1987682b8327691978171852185b2537182708285215321328021808520 0 8 (182207455450603) box21998_15_gram67 box21998_15_gram68
private theorem box21998_15_gram66_checked : box21998_15_gram66.checkToFrom row21998Orientation.signs (fun _ => false) box21998_15_gram62_right = true :=
  Tree.checkToFrom_split_eq box21998_15_gram66_run box21998_15_gram66_left_eq box21998_15_gram66_right_eq box21998_15_gram67_checked box21998_15_gram68_checked

def box21998_15_gram62 : Tree 12 := .split 14 0x76917190978161909130a08771859083718270828521218081308520 2 8 (106116141637369) box21998_15_gram63 box21998_15_gram66
private theorem box21998_15_gram62_checked : box21998_15_gram62.checkToFrom row21998Orientation.signs (fun _ => false) box21998_15_gram58_right = true :=
  Tree.checkToFrom_split_eq box21998_15_gram62_run box21998_15_gram62_left_eq box21998_15_gram62_right_eq box21998_15_gram63_checked box21998_15_gram66_checked

def box21998_15_gram58 : Tree 12 := .split 0 0x0 0 8 (176709175010836) box21998_15_gram59 box21998_15_gram62
theorem box21998_15_gram58_checked : box21998_15_gram58.checkToFrom row21998Orientation.signs (fun _ => false) box21998_15_gram48_right = true :=
  Tree.checkToFrom_split_eq box21998_15_gram58_run box21998_15_gram58_left_eq box21998_15_gram58_right_eq box21998_15_gram59_checked box21998_15_gram62_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
