module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27956Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27956Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27956 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27956_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27956Pattern row27956Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box27956_7_start : Option (Grid 12) := box27956_7_startRows.map Grid.ofRows
private theorem box27956_7_start_eq : (some (angleStart row27956Pattern row27956Cuts (208221114021707, 208590549928640))) = box27956_7_start := by decide +kernel

private def box27956_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27956_7_start.bind (run row27956Orientation.signs 8 0x321098b1738185714371854150212150))).map Grid.toRows)
private def box27956_7_gram0_run0 : Option (Grid 12) := box27956_7_gram0_run0Rows.map Grid.ofRows
private theorem box27956_7_gram0_run0_eq : (box27956_7_start.bind (run row27956Orientation.signs 8 0x321098b1738185714371854150212150)) = box27956_7_gram0_run0 := by decide +kernel

private theorem box27956_7_gram0_run : box27956_7_start.bind (run row27956Orientation.signs 8 0x321098b1738185714371854150212150) = box27956_7_gram0_run0 :=
  box27956_7_gram0_run0_eq

private def box27956_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27956Orientation.signs box27956_7_gram0_run0 0 0 3 7 (102775634401215) false).map Grid.toRows)
private def box27956_7_gram0_left : Option (Grid 12) := box27956_7_gram0_leftRows.map Grid.ofRows
private theorem box27956_7_gram0_left_eq : splitChild? row27956Orientation.signs box27956_7_gram0_run0 0 0 3 7 (102775634401215) false = box27956_7_gram0_left := by decide +kernel

private def box27956_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27956Orientation.signs box27956_7_gram0_run0 0 0 3 7 (102775634401215) true).map Grid.toRows)
private def box27956_7_gram0_right : Option (Grid 12) := box27956_7_gram0_rightRows.map Grid.ofRows
private theorem box27956_7_gram0_right_eq : splitChild? row27956Orientation.signs box27956_7_gram0_run0 0 0 3 7 (102775634401215) true = box27956_7_gram0_right := by decide +kernel

private theorem box27956_7_gram1_run : box27956_7_gram0_left.bind (run row27956Orientation.signs 0 0x0) = box27956_7_gram0_left :=
  run_from_zero row27956Orientation.signs 0 box27956_7_gram0_left

private def box27956_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27956Orientation.signs box27956_7_gram0_left 0 0 3 7 (64681897942836) false).map Grid.toRows)
private def box27956_7_gram1_left : Option (Grid 12) := box27956_7_gram1_leftRows.map Grid.ofRows
private theorem box27956_7_gram1_left_eq : splitChild? row27956Orientation.signs box27956_7_gram0_left 0 0 3 7 (64681897942836) false = box27956_7_gram1_left := by decide +kernel

private def box27956_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27956Orientation.signs box27956_7_gram0_left 0 0 3 7 (64681897942836) true).map Grid.toRows)
private def box27956_7_gram1_right : Option (Grid 12) := box27956_7_gram1_rightRows.map Grid.ofRows
private theorem box27956_7_gram1_right_eq : splitChild? row27956Orientation.signs box27956_7_gram0_left 0 0 3 7 (64681897942836) true = box27956_7_gram1_right := by decide +kernel

private def box27956_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27956_7_gram1_left.bind (run row27956Orientation.signs 32 0x30a5a39550a4a574a75450a3a593a072a352527132717031a7217321213032a5a395a574a17452732173a753a253a352a74242713271213032a552732173a253a053a072a3523271213032a55273a253a3523271213032a55273a253a3523271213032a55273a253a35232714231213032a5a3955273a253a3525341403132a5a395a253437153413270a3954375537150717031))).map Grid.toRows)
private def box27956_7_gram2_run0 : Option (Grid 12) := box27956_7_gram2_run0Rows.map Grid.ofRows
private theorem box27956_7_gram2_run0_eq : (box27956_7_gram1_left.bind (run row27956Orientation.signs 32 0x30a5a39550a4a574a75450a3a593a072a352527132717031a7217321213032a5a395a574a17452732173a753a253a352a74242713271213032a552732173a253a053a072a3523271213032a55273a253a3523271213032a55273a253a3523271213032a55273a253a35232714231213032a5a3955273a253a3525341403132a5a395a253437153413270a3954375537150717031)) = box27956_7_gram2_run0 := by decide +kernel

private def box27956_7_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27956_7_gram2_run0.bind (run row27956Orientation.signs 32 0x30a5a39550a4a574a75450a3a593a072a352527132717031a7217321213032a5a395a574a17452732173a753a253a352a74242713271213032a552732173a253a053a072a3523271213032a55273a253a3523271))).map Grid.toRows)
private def box27956_7_gram2_run32 : Option (Grid 12) := box27956_7_gram2_run32Rows.map Grid.ofRows
private theorem box27956_7_gram2_run32_eq : (box27956_7_gram2_run0.bind (run row27956Orientation.signs 32 0x30a5a39550a4a574a75450a3a593a072a352527132717031a7217321213032a5a395a574a17452732173a753a253a352a74242713271213032a552732173a253a053a072a3523271213032a55273a253a3523271)) = box27956_7_gram2_run32 := by decide +kernel

private def box27956_7_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27956_7_gram2_run32.bind (run row27956Orientation.signs 10 0x30a5a39550a4a574a75450a3a593a072a3525271))).map Grid.toRows)
private def box27956_7_gram2_run64 : Option (Grid 12) := box27956_7_gram2_run64Rows.map Grid.ofRows
private theorem box27956_7_gram2_run64_eq : (box27956_7_gram2_run32.bind (run row27956Orientation.signs 10 0x30a5a39550a4a574a75450a3a593a072a3525271)) = box27956_7_gram2_run64 := by decide +kernel

private theorem box27956_7_gram2_run : box27956_7_gram1_left.bind (run row27956Orientation.signs 74 0x30a5a39550a4a574a75450a3a593a072a352527132717031a7217321213032a5a395a574a17452732173a753a253a352a74242713271213032a552732173a253a053a072a3523271213032a55273a253a3523271213032a55273a253a3523271213032a55273a253a35232714231213032a5a3955273a253a3525341403132a5a395a253437153413270a3954375537150717031) = box27956_7_gram2_run64 :=
  run_from_eq row27956Orientation.signs 32 42 0x30a5a39550a4a574a75450a3a593a072a352527132717031a7217321213032a5a395a574a17452732173a753a253a352a74242713271213032a552732173a253a053a072a3523271213032a55273a253a3523271213032a55273a253a3523271213032a55273a253a35232714231213032a5a3955273a253a3525341403132a5a395a253437153413270a3954375537150717031 box27956_7_gram2_run0_eq (run_from_eq row27956Orientation.signs 32 10 0x30a5a39550a4a574a75450a3a593a072a352527132717031a7217321213032a5a395a574a17452732173a753a253a352a74242713271213032a552732173a253a053a072a3523271213032a55273a253a3523271 box27956_7_gram2_run32_eq (box27956_7_gram2_run64_eq))

def box27956_7_gram2 : Tree 12 := .close 74 0x30a5a39550a4a574a75450a3a593a072a352527132717031a7217321213032a5a395a574a17452732173a753a253a352a74242713271213032a552732173a253a053a072a3523271213032a55273a253a3523271213032a55273a253a3523271213032a55273a253a35232714231213032a5a3955273a253a3525341403132a5a395a253437153413270a3954375537150717031
private theorem box27956_7_gram2_checked : box27956_7_gram2.checkToFrom row27956Orientation.signs (fun _ => false) box27956_7_gram1_left = true :=
  Tree.checkToFrom_close_eq box27956_7_gram2_run (by decide +kernel)

private def box27956_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27956_7_gram1_right.bind (run row27956Orientation.signs 12 0x32a5a395a2535341213064b88471437132a5a39543755371))).map Grid.toRows)
private def box27956_7_gram3_run0 : Option (Grid 12) := box27956_7_gram3_run0Rows.map Grid.ofRows
private theorem box27956_7_gram3_run0_eq : (box27956_7_gram1_right.bind (run row27956Orientation.signs 12 0x32a5a395a2535341213064b88471437132a5a39543755371)) = box27956_7_gram3_run0 := by decide +kernel

private theorem box27956_7_gram3_run : box27956_7_gram1_right.bind (run row27956Orientation.signs 12 0x32a5a395a2535341213064b88471437132a5a39543755371) = box27956_7_gram3_run0 :=
  box27956_7_gram3_run0_eq

private def box27956_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27956Orientation.signs box27956_7_gram3_run0 0 0 3 7 (83728766172025) false).map Grid.toRows)
private def box27956_7_gram3_left : Option (Grid 12) := box27956_7_gram3_leftRows.map Grid.ofRows
private theorem box27956_7_gram3_left_eq : splitChild? row27956Orientation.signs box27956_7_gram3_run0 0 0 3 7 (83728766172025) false = box27956_7_gram3_left := by decide +kernel

private def box27956_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27956Orientation.signs box27956_7_gram3_run0 0 0 3 7 (83728766172025) true).map Grid.toRows)
private def box27956_7_gram3_right : Option (Grid 12) := box27956_7_gram3_rightRows.map Grid.ofRows
private theorem box27956_7_gram3_right_eq : splitChild? row27956Orientation.signs box27956_7_gram3_run0 0 0 3 7 (83728766172025) true = box27956_7_gram3_right := by decide +kernel

private def box27956_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27956_7_gram3_left.bind (run row27956Orientation.signs 31 0xa274a754a593a3525271427132714231a721213032a5a395a574a1745273a753a253a543a35253413270528732a5a3958573a25353714371827170313210))).map Grid.toRows)
private def box27956_7_gram4_run0 : Option (Grid 12) := box27956_7_gram4_run0Rows.map Grid.ofRows
private theorem box27956_7_gram4_run0_eq : (box27956_7_gram3_left.bind (run row27956Orientation.signs 31 0xa274a754a593a3525271427132714231a721213032a5a395a574a1745273a753a253a543a35253413270528732a5a3958573a25353714371827170313210)) = box27956_7_gram4_run0 := by decide +kernel

private theorem box27956_7_gram4_run : box27956_7_gram3_left.bind (run row27956Orientation.signs 31 0xa274a754a593a3525271427132714231a721213032a5a395a574a1745273a753a253a543a35253413270528732a5a3958573a25353714371827170313210) = box27956_7_gram4_run0 :=
  box27956_7_gram4_run0_eq

def box27956_7_gram4 : Tree 12 := .close 31 0xa274a754a593a3525271427132714231a721213032a5a395a574a1745273a753a253a543a35253413270528732a5a3958573a25353714371827170313210
private theorem box27956_7_gram4_checked : box27956_7_gram4.checkToFrom row27956Orientation.signs (fun _ => false) box27956_7_gram3_left = true :=
  Tree.checkToFrom_close_eq box27956_7_gram4_run (by decide +kernel)

private def box27956_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27956_7_gram3_right.bind (run row27956Orientation.signs 32 0x21a9a19792a5a5749574a2745274a17491749172927152714271a721972194a021303210429792a532a5a395a794a574a17491749273a2539043a062a352527194a0a790a7402130321094b892a532a5a395b475a253a543a043a062a352b78152712130321032a5a395b175608491739073a253a543a3525271213064a832a5a395b785a893978398739753a253a543a852a352857184718271527153414031327021303210a395a85497838573817380739853a2534253537143713271703121303210))).map Grid.toRows)
private def box27956_7_gram5_run0 : Option (Grid 12) := box27956_7_gram5_run0Rows.map Grid.ofRows
private theorem box27956_7_gram5_run0_eq : (box27956_7_gram3_right.bind (run row27956Orientation.signs 32 0x21a9a19792a5a5749574a2745274a17491749172927152714271a721972194a021303210429792a532a5a395a794a574a17491749273a2539043a062a352527194a0a790a7402130321094b892a532a5a395b475a253a543a043a062a352b78152712130321032a5a395b175608491739073a253a543a3525271213064a832a5a395b785a893978398739753a253a543a852a352857184718271527153414031327021303210a395a85497838573817380739853a2534253537143713271703121303210)) = box27956_7_gram5_run0 := by decide +kernel

private def box27956_7_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27956_7_gram5_run0.bind (run row27956Orientation.signs 32 0x21a9a19792a5a5749574a2745274a17491749172927152714271a721972194a021303210429792a532a5a395a794a574a17491749273a2539043a062a352527194a0a790a7402130321094b892a532a5a395b475a253a543a043a062a352b78152712130321032a5a395b175608491739073a253a543a3525271213064a832a5a395b785))).map Grid.toRows)
private def box27956_7_gram5_run32 : Option (Grid 12) := box27956_7_gram5_run32Rows.map Grid.ofRows
private theorem box27956_7_gram5_run32_eq : (box27956_7_gram5_run0.bind (run row27956Orientation.signs 32 0x21a9a19792a5a5749574a2745274a17491749172927152714271a721972194a021303210429792a532a5a395a794a574a17491749273a2539043a062a352527194a0a790a7402130321094b892a532a5a395b475a253a543a043a062a352b78152712130321032a5a395b175608491739073a253a543a3525271213064a832a5a395b785)) = box27956_7_gram5_run32 := by decide +kernel

private def box27956_7_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27956_7_gram5_run32.bind (run row27956Orientation.signs 32 0x21a9a19792a5a5749574a2745274a17491749172927152714271a721972194a021303210429792a532a5a395a794a574a17491749273a2539043a062a352527194a0a790))).map Grid.toRows)
private def box27956_7_gram5_run64 : Option (Grid 12) := box27956_7_gram5_run64Rows.map Grid.ofRows
private theorem box27956_7_gram5_run64_eq : (box27956_7_gram5_run32.bind (run row27956Orientation.signs 32 0x21a9a19792a5a5749574a2745274a17491749172927152714271a721972194a021303210429792a532a5a395a794a574a17491749273a2539043a062a352527194a0a790)) = box27956_7_gram5_run64 := by decide +kernel

private def box27956_7_gram5_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27956_7_gram5_run64.bind (run row27956Orientation.signs 2 0x21a9a197))).map Grid.toRows)
private def box27956_7_gram5_run96 : Option (Grid 12) := box27956_7_gram5_run96Rows.map Grid.ofRows
private theorem box27956_7_gram5_run96_eq : (box27956_7_gram5_run64.bind (run row27956Orientation.signs 2 0x21a9a197)) = box27956_7_gram5_run96 := by decide +kernel

private theorem box27956_7_gram5_run : box27956_7_gram3_right.bind (run row27956Orientation.signs 98 0x21a9a19792a5a5749574a2745274a17491749172927152714271a721972194a021303210429792a532a5a395a794a574a17491749273a2539043a062a352527194a0a790a7402130321094b892a532a5a395b475a253a543a043a062a352b78152712130321032a5a395b175608491739073a253a543a3525271213064a832a5a395b785a893978398739753a253a543a852a352857184718271527153414031327021303210a395a85497838573817380739853a2534253537143713271703121303210) = box27956_7_gram5_run96 :=
  run_from_eq row27956Orientation.signs 32 66 0x21a9a19792a5a5749574a2745274a17491749172927152714271a721972194a021303210429792a532a5a395a794a574a17491749273a2539043a062a352527194a0a790a7402130321094b892a532a5a395b475a253a543a043a062a352b78152712130321032a5a395b175608491739073a253a543a3525271213064a832a5a395b785a893978398739753a253a543a852a352857184718271527153414031327021303210a395a85497838573817380739853a2534253537143713271703121303210 box27956_7_gram5_run0_eq (run_from_eq row27956Orientation.signs 32 34 0x21a9a19792a5a5749574a2745274a17491749172927152714271a721972194a021303210429792a532a5a395a794a574a17491749273a2539043a062a352527194a0a790a7402130321094b892a532a5a395b475a253a543a043a062a352b78152712130321032a5a395b175608491739073a253a543a3525271213064a832a5a395b785 box27956_7_gram5_run32_eq (run_from_eq row27956Orientation.signs 32 2 0x21a9a19792a5a5749574a2745274a17491749172927152714271a721972194a021303210429792a532a5a395a794a574a17491749273a2539043a062a352527194a0a790 box27956_7_gram5_run64_eq (box27956_7_gram5_run96_eq)))

def box27956_7_gram5 : Tree 12 := .close 98 0x21a9a19792a5a5749574a2745274a17491749172927152714271a721972194a021303210429792a532a5a395a794a574a17491749273a2539043a062a352527194a0a790a7402130321094b892a532a5a395b475a253a543a043a062a352b78152712130321032a5a395b175608491739073a253a543a3525271213064a832a5a395b785a893978398739753a253a543a852a352857184718271527153414031327021303210a395a85497838573817380739853a2534253537143713271703121303210
private theorem box27956_7_gram5_checked : box27956_7_gram5.checkToFrom row27956Orientation.signs (fun _ => false) box27956_7_gram3_right = true :=
  Tree.checkToFrom_close_eq box27956_7_gram5_run (by decide +kernel)

def box27956_7_gram3 : Tree 12 := .split 12 0x32a5a395a2535341213064b88471437132a5a39543755371 3 7 (83728766172025) box27956_7_gram4 box27956_7_gram5
private theorem box27956_7_gram3_checked : box27956_7_gram3.checkToFrom row27956Orientation.signs (fun _ => false) box27956_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box27956_7_gram3_run box27956_7_gram3_left_eq box27956_7_gram3_right_eq box27956_7_gram4_checked box27956_7_gram5_checked

def box27956_7_gram1 : Tree 12 := .split 0 0x0 3 7 (64681897942836) box27956_7_gram2 box27956_7_gram3
private theorem box27956_7_gram1_checked : box27956_7_gram1.checkToFrom row27956Orientation.signs (fun _ => false) box27956_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box27956_7_gram1_run box27956_7_gram1_left_eq box27956_7_gram1_right_eq box27956_7_gram2_checked box27956_7_gram3_checked

private def box27956_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27956_7_gram0_right.bind (run row27956Orientation.signs 32 0xa154a593a19395739173a35252717321532121303210a574a274a174a7939783a352a742527142717321532121303210a395a295928382715271213053103210987597832173975392534253504343713271))).map Grid.toRows)
private def box27956_7_gram6_run0 : Option (Grid 12) := box27956_7_gram6_run0Rows.map Grid.ofRows
private theorem box27956_7_gram6_run0_eq : (box27956_7_gram0_right.bind (run row27956Orientation.signs 32 0xa154a593a19395739173a35252717321532121303210a574a274a174a7939783a352a742527142717321532121303210a395a295928382715271213053103210987597832173975392534253504343713271)) = box27956_7_gram6_run0 := by decide +kernel

private def box27956_7_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27956_7_gram6_run0.bind (run row27956Orientation.signs 9 0xa154a593a19395739173a352527173215321))).map Grid.toRows)
private def box27956_7_gram6_run32 : Option (Grid 12) := box27956_7_gram6_run32Rows.map Grid.ofRows
private theorem box27956_7_gram6_run32_eq : (box27956_7_gram6_run0.bind (run row27956Orientation.signs 9 0xa154a593a19395739173a352527173215321)) = box27956_7_gram6_run32 := by decide +kernel

private theorem box27956_7_gram6_run : box27956_7_gram0_right.bind (run row27956Orientation.signs 41 0xa154a593a19395739173a35252717321532121303210a574a274a174a7939783a352a742527142717321532121303210a395a295928382715271213053103210987597832173975392534253504343713271) = box27956_7_gram6_run32 :=
  run_from_eq row27956Orientation.signs 32 9 0xa154a593a19395739173a35252717321532121303210a574a274a174a7939783a352a742527142717321532121303210a395a295928382715271213053103210987597832173975392534253504343713271 box27956_7_gram6_run0_eq (box27956_7_gram6_run32_eq)

def box27956_7_gram6 : Tree 12 := .close 41 0xa154a593a19395739173a35252717321532121303210a574a274a174a7939783a352a742527142717321532121303210a395a295928382715271213053103210987597832173975392534253504343713271
private theorem box27956_7_gram6_checked : box27956_7_gram6.checkToFrom row27956Orientation.signs (fun _ => false) box27956_7_gram0_right = true :=
  Tree.checkToFrom_close_eq box27956_7_gram6_run (by decide +kernel)

def box27956_7_gram0 : Tree 12 := .split 8 0x321098b1738185714371854150212150 3 7 (102775634401215) box27956_7_gram1 box27956_7_gram6
private theorem box27956_7_gram0_checked : box27956_7_gram0.checkToFrom row27956Orientation.signs (fun _ => false) box27956_7_start = true :=
  Tree.checkToFrom_split_eq box27956_7_gram0_run box27956_7_gram0_left_eq box27956_7_gram0_right_eq box27956_7_gram1_checked box27956_7_gram6_checked

def box27956_7 : CoherenceTree 12 := .box box27956_7_gram0

theorem box27956_7_checked : box27956_7.withAngles row27956Pattern row27956Orientation.signs row27956Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27956Pattern) (s := row27956Orientation.signs) (cuts := row27956Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box27956_7_gram0)
    box27956_7_start_eq box27956_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
