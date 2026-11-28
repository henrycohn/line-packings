module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Data
public import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12112 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def box12112_29_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12112Pattern row12112Cuts (209144703789039, 209329421742506)))).map Grid.toRows)
def box12112_29_start : Option (Grid 12) := box12112_29_startRows.map Grid.ofRows
theorem box12112_29_start_eq : (some (angleStart row12112Pattern row12112Cuts (209144703789039, 209329421742506))) = box12112_29_start := by decide +kernel

def box12112_29_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_start.bind (run row12112Orientation.signs 5 0x3210b387b89740316320))).map Grid.toRows)
def box12112_29_gram0_run0 : Option (Grid 12) := box12112_29_gram0_run0Rows.map Grid.ofRows
theorem box12112_29_gram0_run0_eq : (box12112_29_start.bind (run row12112Orientation.signs 5 0x3210b387b89740316320)) = box12112_29_gram0_run0 := by decide +kernel

theorem box12112_29_gram0_run : box12112_29_start.bind (run row12112Orientation.signs 5 0x3210b387b89740316320) = box12112_29_gram0_run0 :=
  box12112_29_gram0_run0_eq

def box12112_29_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram0_run0 0 0 3 6 (21381568041010) false).map Grid.toRows)
def box12112_29_gram0_left : Option (Grid 12) := box12112_29_gram0_leftRows.map Grid.ofRows
theorem box12112_29_gram0_left_eq : splitChild? row12112Orientation.signs box12112_29_gram0_run0 0 0 3 6 (21381568041010) false = box12112_29_gram0_left := by decide +kernel

def box12112_29_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram0_run0 0 0 3 6 (21381568041010) true).map Grid.toRows)
def box12112_29_gram0_right : Option (Grid 12) := box12112_29_gram0_rightRows.map Grid.ofRows
theorem box12112_29_gram0_right_eq : splitChild? row12112Orientation.signs box12112_29_gram0_run0 0 0 3 6 (21381568041010) true = box12112_29_gram0_right := by decide +kernel

theorem box12112_29_gram1_run : box12112_29_gram0_left.bind (run row12112Orientation.signs 0 0x0) = box12112_29_gram0_left :=
  run_from_zero row12112Orientation.signs 0 box12112_29_gram0_left

def box12112_29_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram0_left 0 0 3 6 (-72592358809738) false).map Grid.toRows)
def box12112_29_gram1_left : Option (Grid 12) := box12112_29_gram1_leftRows.map Grid.ofRows
theorem box12112_29_gram1_left_eq : splitChild? row12112Orientation.signs box12112_29_gram0_left 0 0 3 6 (-72592358809738) false = box12112_29_gram1_left := by decide +kernel

def box12112_29_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram0_left 0 0 3 6 (-72592358809738) true).map Grid.toRows)
def box12112_29_gram1_right : Option (Grid 12) := box12112_29_gram1_rightRows.map Grid.ofRows
theorem box12112_29_gram1_right_eq : splitChild? row12112Orientation.signs box12112_29_gram0_left 0 0 3 6 (-72592358809738) true = box12112_29_gram1_right := by decide +kernel

theorem box12112_29_gram75_run : box12112_29_gram1_right.bind (run row12112Orientation.signs 0 0x0) = box12112_29_gram1_right :=
  run_from_zero row12112Orientation.signs 0 box12112_29_gram1_right

def box12112_29_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1_right 0 0 2 8 (-119328273203173) false).map Grid.toRows)
def box12112_29_gram75_left : Option (Grid 12) := box12112_29_gram75_leftRows.map Grid.ofRows
theorem box12112_29_gram75_left_eq : splitChild? row12112Orientation.signs box12112_29_gram1_right 0 0 2 8 (-119328273203173) false = box12112_29_gram75_left := by decide +kernel

def box12112_29_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1_right 0 0 2 8 (-119328273203173) true).map Grid.toRows)
def box12112_29_gram75_right : Option (Grid 12) := box12112_29_gram75_rightRows.map Grid.ofRows
theorem box12112_29_gram75_right_eq : splitChild? row12112Orientation.signs box12112_29_gram1_right 0 0 2 8 (-119328273203173) true = box12112_29_gram75_right := by decide +kernel

def box12112_29_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram75_left.bind (run row12112Orientation.signs 1 0x3280))).map Grid.toRows)
def box12112_29_gram76_run0 : Option (Grid 12) := box12112_29_gram76_run0Rows.map Grid.ofRows
theorem box12112_29_gram76_run0_eq : (box12112_29_gram75_left.bind (run row12112Orientation.signs 1 0x3280)) = box12112_29_gram76_run0 := by decide +kernel

theorem box12112_29_gram76_run : box12112_29_gram75_left.bind (run row12112Orientation.signs 1 0x3280) = box12112_29_gram76_run0 :=
  box12112_29_gram76_run0_eq

def box12112_29_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram76_run0 0 0 2 3 (77719877655891) false).map Grid.toRows)
def box12112_29_gram76_left : Option (Grid 12) := box12112_29_gram76_leftRows.map Grid.ofRows
theorem box12112_29_gram76_left_eq : splitChild? row12112Orientation.signs box12112_29_gram76_run0 0 0 2 3 (77719877655891) false = box12112_29_gram76_left := by decide +kernel

def box12112_29_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram76_run0 0 0 2 3 (77719877655891) true).map Grid.toRows)
def box12112_29_gram76_right : Option (Grid 12) := box12112_29_gram76_rightRows.map Grid.ofRows
theorem box12112_29_gram76_right_eq : splitChild? row12112Orientation.signs box12112_29_gram76_run0 0 0 2 3 (77719877655891) true = box12112_29_gram76_right := by decide +kernel

def box12112_29_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram76_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
def box12112_29_gram77_run0 : Option (Grid 12) := box12112_29_gram77_run0Rows.map Grid.ofRows
theorem box12112_29_gram77_run0_eq : (box12112_29_gram76_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_29_gram77_run0 := by decide +kernel

theorem box12112_29_gram77_run : box12112_29_gram76_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_29_gram77_run0 :=
  box12112_29_gram77_run0_eq

def box12112_29_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram77_run0 0 0 3 6 (-25605395384364) false).map Grid.toRows)
def box12112_29_gram77_left : Option (Grid 12) := box12112_29_gram77_leftRows.map Grid.ofRows
theorem box12112_29_gram77_left_eq : splitChild? row12112Orientation.signs box12112_29_gram77_run0 0 0 3 6 (-25605395384364) false = box12112_29_gram77_left := by decide +kernel

def box12112_29_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram77_run0 0 0 3 6 (-25605395384364) true).map Grid.toRows)
def box12112_29_gram77_right : Option (Grid 12) := box12112_29_gram77_rightRows.map Grid.ofRows
theorem box12112_29_gram77_right_eq : splitChild? row12112Orientation.signs box12112_29_gram77_run0 0 0 3 6 (-25605395384364) true = box12112_29_gram77_right := by decide +kernel

theorem box12112_29_gram78_run : box12112_29_gram77_left.bind (run row12112Orientation.signs 0 0x0) = box12112_29_gram77_left :=
  run_from_zero row12112Orientation.signs 0 box12112_29_gram77_left

def box12112_29_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram77_left 0 0 2 8 (-159953758446228) false).map Grid.toRows)
def box12112_29_gram78_left : Option (Grid 12) := box12112_29_gram78_leftRows.map Grid.ofRows
theorem box12112_29_gram78_left_eq : splitChild? row12112Orientation.signs box12112_29_gram77_left 0 0 2 8 (-159953758446228) false = box12112_29_gram78_left := by decide +kernel

def box12112_29_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram77_left 0 0 2 8 (-159953758446228) true).map Grid.toRows)
def box12112_29_gram78_right : Option (Grid 12) := box12112_29_gram78_rightRows.map Grid.ofRows
theorem box12112_29_gram78_right_eq : splitChild? row12112Orientation.signs box12112_29_gram77_left 0 0 2 8 (-159953758446228) true = box12112_29_gram78_right := by decide +kernel

theorem box12112_29_gram96_run : box12112_29_gram78_right.bind (run row12112Orientation.signs 0 0x0) = box12112_29_gram78_right :=
  run_from_zero row12112Orientation.signs 0 box12112_29_gram78_right

def box12112_29_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram78_right 0 0 2 3 (53523501159865) false).map Grid.toRows)
def box12112_29_gram96_left : Option (Grid 12) := box12112_29_gram96_leftRows.map Grid.ofRows
theorem box12112_29_gram96_left_eq : splitChild? row12112Orientation.signs box12112_29_gram78_right 0 0 2 3 (53523501159865) false = box12112_29_gram96_left := by decide +kernel

def box12112_29_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram78_right 0 0 2 3 (53523501159865) true).map Grid.toRows)
def box12112_29_gram96_right : Option (Grid 12) := box12112_29_gram96_rightRows.map Grid.ofRows
theorem box12112_29_gram96_right_eq : splitChild? row12112Orientation.signs box12112_29_gram78_right 0 0 2 3 (53523501159865) true = box12112_29_gram96_right := by decide +kernel

def box12112_29_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram96_left.bind (run row12112Orientation.signs 2 0x60322130))).map Grid.toRows)
def box12112_29_gram97_run0 : Option (Grid 12) := box12112_29_gram97_run0Rows.map Grid.ofRows
theorem box12112_29_gram97_run0_eq : (box12112_29_gram96_left.bind (run row12112Orientation.signs 2 0x60322130)) = box12112_29_gram97_run0 := by decide +kernel

theorem box12112_29_gram97_run : box12112_29_gram96_left.bind (run row12112Orientation.signs 2 0x60322130) = box12112_29_gram97_run0 :=
  box12112_29_gram97_run0_eq

def box12112_29_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram97_run0 0 0 3 6 (-49098877097051) false).map Grid.toRows)
def box12112_29_gram97_left : Option (Grid 12) := box12112_29_gram97_leftRows.map Grid.ofRows
theorem box12112_29_gram97_left_eq : splitChild? row12112Orientation.signs box12112_29_gram97_run0 0 0 3 6 (-49098877097051) false = box12112_29_gram97_left := by decide +kernel

def box12112_29_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram97_run0 0 0 3 6 (-49098877097051) true).map Grid.toRows)
def box12112_29_gram97_right : Option (Grid 12) := box12112_29_gram97_rightRows.map Grid.ofRows
theorem box12112_29_gram97_right_eq : splitChild? row12112Orientation.signs box12112_29_gram97_run0 0 0 3 6 (-49098877097051) true = box12112_29_gram97_right := by decide +kernel

def box12112_29_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram97_right.bind (run row12112Orientation.signs 6 0x726351635162653261326130))).map Grid.toRows)
def box12112_29_gram119_run0 : Option (Grid 12) := box12112_29_gram119_run0Rows.map Grid.ofRows
theorem box12112_29_gram119_run0_eq : (box12112_29_gram97_right.bind (run row12112Orientation.signs 6 0x726351635162653261326130)) = box12112_29_gram119_run0 := by decide +kernel

theorem box12112_29_gram119_run : box12112_29_gram97_right.bind (run row12112Orientation.signs 6 0x726351635162653261326130) = box12112_29_gram119_run0 :=
  box12112_29_gram119_run0_eq

def box12112_29_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram119_run0 0 0 2 8 (-139641015824701) false).map Grid.toRows)
def box12112_29_gram119_left : Option (Grid 12) := box12112_29_gram119_leftRows.map Grid.ofRows
theorem box12112_29_gram119_left_eq : splitChild? row12112Orientation.signs box12112_29_gram119_run0 0 0 2 8 (-139641015824701) false = box12112_29_gram119_left := by decide +kernel

def box12112_29_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram119_run0 0 0 2 8 (-139641015824701) true).map Grid.toRows)
def box12112_29_gram119_right : Option (Grid 12) := box12112_29_gram119_rightRows.map Grid.ofRows
theorem box12112_29_gram119_right_eq : splitChild? row12112Orientation.signs box12112_29_gram119_run0 0 0 2 8 (-139641015824701) true = box12112_29_gram119_right := by decide +kernel

theorem box12112_29_gram120_run : box12112_29_gram119_left.bind (run row12112Orientation.signs 0 0x0) = box12112_29_gram119_left :=
  run_from_zero row12112Orientation.signs 0 box12112_29_gram119_left

def box12112_29_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram119_left 0 0 2 3 (41425312911852) false).map Grid.toRows)
def box12112_29_gram120_left : Option (Grid 12) := box12112_29_gram120_leftRows.map Grid.ofRows
theorem box12112_29_gram120_left_eq : splitChild? row12112Orientation.signs box12112_29_gram119_left 0 0 2 3 (41425312911852) false = box12112_29_gram120_left := by decide +kernel

def box12112_29_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram119_left 0 0 2 3 (41425312911852) true).map Grid.toRows)
def box12112_29_gram120_right : Option (Grid 12) := box12112_29_gram120_rightRows.map Grid.ofRows
theorem box12112_29_gram120_right_eq : splitChild? row12112Orientation.signs box12112_29_gram119_left 0 0 2 3 (41425312911852) true = box12112_29_gram120_right := by decide +kernel

def box12112_29_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram77_right.bind (run row12112Orientation.signs 1 0x6130))).map Grid.toRows)
def box12112_29_gram191_run0 : Option (Grid 12) := box12112_29_gram191_run0Rows.map Grid.ofRows
theorem box12112_29_gram191_run0_eq : (box12112_29_gram77_right.bind (run row12112Orientation.signs 1 0x6130)) = box12112_29_gram191_run0 := by decide +kernel

theorem box12112_29_gram191_run : box12112_29_gram77_right.bind (run row12112Orientation.signs 1 0x6130) = box12112_29_gram191_run0 :=
  box12112_29_gram191_run0_eq

def box12112_29_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram191_run0 0 0 2 8 (-164328847472840) false).map Grid.toRows)
def box12112_29_gram191_left : Option (Grid 12) := box12112_29_gram191_leftRows.map Grid.ofRows
theorem box12112_29_gram191_left_eq : splitChild? row12112Orientation.signs box12112_29_gram191_run0 0 0 2 8 (-164328847472840) false = box12112_29_gram191_left := by decide +kernel

def box12112_29_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram191_run0 0 0 2 8 (-164328847472840) true).map Grid.toRows)
def box12112_29_gram191_right : Option (Grid 12) := box12112_29_gram191_rightRows.map Grid.ofRows
theorem box12112_29_gram191_right_eq : splitChild? row12112Orientation.signs box12112_29_gram191_run0 0 0 2 8 (-164328847472840) true = box12112_29_gram191_right := by decide +kernel

def box12112_29_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram191_left.bind (run row12112Orientation.signs 32 0x728572838273508280327032758032807285728382735082803270327580328072857283827350828032703275803280728572838273b17350827532803270323280b3877285728382735062b832753265328032328080323280728382737563763265328032328072838273803232807263b08280323280))).map Grid.toRows)
def box12112_29_gram192_run0 : Option (Grid 12) := box12112_29_gram192_run0Rows.map Grid.ofRows
theorem box12112_29_gram192_run0_eq : (box12112_29_gram191_left.bind (run row12112Orientation.signs 32 0x728572838273508280327032758032807285728382735082803270327580328072857283827350828032703275803280728572838273b17350827532803270323280b3877285728382735062b832753265328032328080323280728382737563763265328032328072838273803232807263b08280323280)) = box12112_29_gram192_run0 := by decide +kernel

def box12112_29_gram192_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram192_run0.bind (run row12112Orientation.signs 28 0x728572838273508280327032758032807285728382735082803270327580328072857283827350828032703275803280728572838273b173))).map Grid.toRows)
def box12112_29_gram192_run32 : Option (Grid 12) := box12112_29_gram192_run32Rows.map Grid.ofRows
theorem box12112_29_gram192_run32_eq : (box12112_29_gram192_run0.bind (run row12112Orientation.signs 28 0x728572838273508280327032758032807285728382735082803270327580328072857283827350828032703275803280728572838273b173)) = box12112_29_gram192_run32 := by decide +kernel

theorem box12112_29_gram192_run : box12112_29_gram191_left.bind (run row12112Orientation.signs 60 0x728572838273508280327032758032807285728382735082803270327580328072857283827350828032703275803280728572838273b17350827532803270323280b3877285728382735062b832753265328032328080323280728382737563763265328032328072838273803232807263b08280323280) = box12112_29_gram192_run32 :=
  run_from_eq row12112Orientation.signs 32 28 0x728572838273508280327032758032807285728382735082803270327580328072857283827350828032703275803280728572838273b17350827532803270323280b3877285728382735062b832753265328032328080323280728382737563763265328032328072838273803232807263b08280323280 box12112_29_gram192_run0_eq (box12112_29_gram192_run32_eq)

def box12112_29_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram192_run32 0 0 3 6 (-2111913671677) false).map Grid.toRows)
def box12112_29_gram192_left : Option (Grid 12) := box12112_29_gram192_leftRows.map Grid.ofRows
theorem box12112_29_gram192_left_eq : splitChild? row12112Orientation.signs box12112_29_gram192_run32 0 0 3 6 (-2111913671677) false = box12112_29_gram192_left := by decide +kernel

def box12112_29_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram192_run32 0 0 3 6 (-2111913671677) true).map Grid.toRows)
def box12112_29_gram192_right : Option (Grid 12) := box12112_29_gram192_rightRows.map Grid.ofRows
theorem box12112_29_gram192_right_eq : splitChild? row12112Orientation.signs box12112_29_gram192_run32 0 0 3 6 (-2111913671677) true = box12112_29_gram192_right := by decide +kernel

def box12112_29_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram192_left.bind (run row12112Orientation.signs 32 0x6197b387917672857283b8738273b2635082b372506276326532803270326032758032806197b38772857283b87382735082b3725062653271326132803270326032758032802130b387917672857283b8738273b2635082b372506276326532803270327580328072857283827350825062653280327032603275803280b38772857283b8738273b263a7b25082b37250626532613280327032603275803280b38772857283b8738273b2635082b37250626532803270327580328072857283827350825062653280327032603275803280728572838273508271328032703275803280728572838273b2635082506265328032703260327580328072857283827350828032703275803280b38772857283b87382735082b37291725062653280327032603275803280213092867285728386738273b2635082b37250628632653280327032603275803280))).map Grid.toRows)
def box12112_29_gram193_run0 : Option (Grid 12) := box12112_29_gram193_run0Rows.map Grid.ofRows
theorem box12112_29_gram193_run0_eq : (box12112_29_gram192_left.bind (run row12112Orientation.signs 32 0x6197b387917672857283b8738273b2635082b372506276326532803270326032758032806197b38772857283b87382735082b3725062653271326132803270326032758032802130b387917672857283b8738273b2635082b372506276326532803270327580328072857283827350825062653280327032603275803280b38772857283b8738273b263a7b25082b37250626532613280327032603275803280b38772857283b8738273b2635082b37250626532803270327580328072857283827350825062653280327032603275803280728572838273508271328032703275803280728572838273b2635082506265328032703260327580328072857283827350828032703275803280b38772857283b87382735082b37291725062653280327032603275803280213092867285728386738273b2635082b37250628632653280327032603275803280)) = box12112_29_gram193_run0 := by decide +kernel

def box12112_29_gram193_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram193_run0.bind (run row12112Orientation.signs 32 0x6197b387917672857283b8738273b2635082b372506276326532803270326032758032806197b38772857283b87382735082b3725062653271326132803270326032758032802130b387917672857283b8738273b2635082b372506276326532803270327580328072857283827350825062653280327032603275803280b38772857283b8738273b263a7b25082b37250626532613280327032603275803280b38772857283b8738273b2635082b37250626532803270327580328072857283827350825062653280327032603275803280728572838273508271328032703275803280728572838273b2635082506265328032703260327580328072857283827350828032703275803280))).map Grid.toRows)
def box12112_29_gram193_run32 : Option (Grid 12) := box12112_29_gram193_run32Rows.map Grid.ofRows
theorem box12112_29_gram193_run32_eq : (box12112_29_gram193_run0.bind (run row12112Orientation.signs 32 0x6197b387917672857283b8738273b2635082b372506276326532803270326032758032806197b38772857283b87382735082b3725062653271326132803270326032758032802130b387917672857283b8738273b2635082b372506276326532803270327580328072857283827350825062653280327032603275803280b38772857283b8738273b263a7b25082b37250626532613280327032603275803280b38772857283b8738273b2635082b37250626532803270327580328072857283827350825062653280327032603275803280728572838273508271328032703275803280728572838273b2635082506265328032703260327580328072857283827350828032703275803280)) = box12112_29_gram193_run32 := by decide +kernel

def box12112_29_gram193_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram193_run32.bind (run row12112Orientation.signs 32 0x6197b387917672857283b8738273b2635082b372506276326532803270326032758032806197b38772857283b87382735082b3725062653271326132803270326032758032802130b387917672857283b8738273b2635082b372506276326532803270327580328072857283827350825062653280327032603275803280b38772857283b8738273b263a7b25082b37250626532613280327032603275803280b38772857283b8738273b2635082b37250626532803270327580328072857283827350825062653280327032))).map Grid.toRows)
def box12112_29_gram193_run64 : Option (Grid 12) := box12112_29_gram193_run64Rows.map Grid.ofRows
theorem box12112_29_gram193_run64_eq : (box12112_29_gram193_run32.bind (run row12112Orientation.signs 32 0x6197b387917672857283b8738273b2635082b372506276326532803270326032758032806197b38772857283b87382735082b3725062653271326132803270326032758032802130b387917672857283b8738273b2635082b372506276326532803270327580328072857283827350825062653280327032603275803280b38772857283b8738273b263a7b25082b37250626532613280327032603275803280b38772857283b8738273b2635082b37250626532803270327580328072857283827350825062653280327032)) = box12112_29_gram193_run64 := by decide +kernel

def box12112_29_gram193_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram193_run64.bind (run row12112Orientation.signs 32 0x6197b387917672857283b8738273b2635082b372506276326532803270326032758032806197b38772857283b87382735082b3725062653271326132803270326032758032802130b387917672857283b8738273b2635082b372506276326532803270327580328072857283827350825062653280327032603275803280b38772857283b8738273b263a7b2))).map Grid.toRows)
def box12112_29_gram193_run96 : Option (Grid 12) := box12112_29_gram193_run96Rows.map Grid.ofRows
theorem box12112_29_gram193_run96_eq : (box12112_29_gram193_run64.bind (run row12112Orientation.signs 32 0x6197b387917672857283b8738273b2635082b372506276326532803270326032758032806197b38772857283b87382735082b3725062653271326132803270326032758032802130b387917672857283b8738273b2635082b372506276326532803270327580328072857283827350825062653280327032603275803280b38772857283b8738273b263a7b2)) = box12112_29_gram193_run96 := by decide +kernel

def box12112_29_gram193_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram193_run96.bind (run row12112Orientation.signs 32 0x6197b387917672857283b8738273b2635082b372506276326532803270326032758032806197b38772857283b87382735082b3725062653271326132803270326032758032802130b3879176))).map Grid.toRows)
def box12112_29_gram193_run128 : Option (Grid 12) := box12112_29_gram193_run128Rows.map Grid.ofRows
theorem box12112_29_gram193_run128_eq : (box12112_29_gram193_run96.bind (run row12112Orientation.signs 32 0x6197b387917672857283b8738273b2635082b372506276326532803270326032758032806197b38772857283b87382735082b3725062653271326132803270326032758032802130b3879176)) = box12112_29_gram193_run128 := by decide +kernel

def box12112_29_gram193_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram193_run128.bind (run row12112Orientation.signs 6 0x6197b387917672857283b873))).map Grid.toRows)
def box12112_29_gram193_run160 : Option (Grid 12) := box12112_29_gram193_run160Rows.map Grid.ofRows
theorem box12112_29_gram193_run160_eq : (box12112_29_gram193_run128.bind (run row12112Orientation.signs 6 0x6197b387917672857283b873)) = box12112_29_gram193_run160 := by decide +kernel

theorem box12112_29_gram193_run : box12112_29_gram192_left.bind (run row12112Orientation.signs 166 0x6197b387917672857283b8738273b2635082b372506276326532803270326032758032806197b38772857283b87382735082b3725062653271326132803270326032758032802130b387917672857283b8738273b2635082b372506276326532803270327580328072857283827350825062653280327032603275803280b38772857283b8738273b263a7b25082b37250626532613280327032603275803280b38772857283b8738273b2635082b37250626532803270327580328072857283827350825062653280327032603275803280728572838273508271328032703275803280728572838273b2635082506265328032703260327580328072857283827350828032703275803280b38772857283b87382735082b37291725062653280327032603275803280213092867285728386738273b2635082b37250628632653280327032603275803280) = box12112_29_gram193_run160 :=
  run_from_eq row12112Orientation.signs 32 134 0x6197b387917672857283b8738273b2635082b372506276326532803270326032758032806197b38772857283b87382735082b3725062653271326132803270326032758032802130b387917672857283b8738273b2635082b372506276326532803270327580328072857283827350825062653280327032603275803280b38772857283b8738273b263a7b25082b37250626532613280327032603275803280b38772857283b8738273b2635082b37250626532803270327580328072857283827350825062653280327032603275803280728572838273508271328032703275803280728572838273b2635082506265328032703260327580328072857283827350828032703275803280b38772857283b87382735082b37291725062653280327032603275803280213092867285728386738273b2635082b37250628632653280327032603275803280 box12112_29_gram193_run0_eq (run_from_eq row12112Orientation.signs 32 102 0x6197b387917672857283b8738273b2635082b372506276326532803270326032758032806197b38772857283b87382735082b3725062653271326132803270326032758032802130b387917672857283b8738273b2635082b372506276326532803270327580328072857283827350825062653280327032603275803280b38772857283b8738273b263a7b25082b37250626532613280327032603275803280b38772857283b8738273b2635082b37250626532803270327580328072857283827350825062653280327032603275803280728572838273508271328032703275803280728572838273b2635082506265328032703260327580328072857283827350828032703275803280 box12112_29_gram193_run32_eq (run_from_eq row12112Orientation.signs 32 70 0x6197b387917672857283b8738273b2635082b372506276326532803270326032758032806197b38772857283b87382735082b3725062653271326132803270326032758032802130b387917672857283b8738273b2635082b372506276326532803270327580328072857283827350825062653280327032603275803280b38772857283b8738273b263a7b25082b37250626532613280327032603275803280b38772857283b8738273b2635082b37250626532803270327580328072857283827350825062653280327032 box12112_29_gram193_run64_eq (run_from_eq row12112Orientation.signs 32 38 0x6197b387917672857283b8738273b2635082b372506276326532803270326032758032806197b38772857283b87382735082b3725062653271326132803270326032758032802130b387917672857283b8738273b2635082b372506276326532803270327580328072857283827350825062653280327032603275803280b38772857283b8738273b263a7b2 box12112_29_gram193_run96_eq (run_from_eq row12112Orientation.signs 32 6 0x6197b387917672857283b8738273b2635082b372506276326532803270326032758032806197b38772857283b87382735082b3725062653271326132803270326032758032802130b3879176 box12112_29_gram193_run128_eq (box12112_29_gram193_run160_eq)))))

def box12112_29_gram193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram193_run160 0 0 3 6 (-13858654528021) false).map Grid.toRows)
def box12112_29_gram193_left : Option (Grid 12) := box12112_29_gram193_leftRows.map Grid.ofRows
theorem box12112_29_gram193_left_eq : splitChild? row12112Orientation.signs box12112_29_gram193_run160 0 0 3 6 (-13858654528021) false = box12112_29_gram193_left := by decide +kernel

def box12112_29_gram193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram193_run160 0 0 3 6 (-13858654528021) true).map Grid.toRows)
def box12112_29_gram193_right : Option (Grid 12) := box12112_29_gram193_rightRows.map Grid.ofRows
theorem box12112_29_gram193_right_eq : splitChild? row12112Orientation.signs box12112_29_gram193_run160 0 0 3 6 (-13858654528021) true = box12112_29_gram193_right := by decide +kernel

theorem box12112_29_gram207_run : box12112_29_gram191_right.bind (run row12112Orientation.signs 0 0x0) = box12112_29_gram191_right :=
  run_from_zero row12112Orientation.signs 0 box12112_29_gram191_right

def box12112_29_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram191_right 0 0 2 3 (53523501159865) false).map Grid.toRows)
def box12112_29_gram207_left : Option (Grid 12) := box12112_29_gram207_leftRows.map Grid.ofRows
theorem box12112_29_gram207_left_eq : splitChild? row12112Orientation.signs box12112_29_gram191_right 0 0 2 3 (53523501159865) false = box12112_29_gram207_left := by decide +kernel

def box12112_29_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram191_right 0 0 2 3 (53523501159865) true).map Grid.toRows)
def box12112_29_gram207_right : Option (Grid 12) := box12112_29_gram207_rightRows.map Grid.ofRows
theorem box12112_29_gram207_right_eq : splitChild? row12112Orientation.signs box12112_29_gram191_right 0 0 2 3 (53523501159865) true = box12112_29_gram207_right := by decide +kernel

def box12112_29_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram207_left.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
def box12112_29_gram208_run0 : Option (Grid 12) := box12112_29_gram208_run0Rows.map Grid.ofRows
theorem box12112_29_gram208_run0_eq : (box12112_29_gram207_left.bind (run row12112Orientation.signs 1 0x2130)) = box12112_29_gram208_run0 := by decide +kernel

theorem box12112_29_gram208_run : box12112_29_gram207_left.bind (run row12112Orientation.signs 1 0x2130) = box12112_29_gram208_run0 :=
  box12112_29_gram208_run0_eq

def box12112_29_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram208_run0 0 0 3 6 (-2111913671677) false).map Grid.toRows)
def box12112_29_gram208_left : Option (Grid 12) := box12112_29_gram208_leftRows.map Grid.ofRows
theorem box12112_29_gram208_left_eq : splitChild? row12112Orientation.signs box12112_29_gram208_run0 0 0 3 6 (-2111913671677) false = box12112_29_gram208_left := by decide +kernel

def box12112_29_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram208_run0 0 0 3 6 (-2111913671677) true).map Grid.toRows)
def box12112_29_gram208_right : Option (Grid 12) := box12112_29_gram208_rightRows.map Grid.ofRows
theorem box12112_29_gram208_right_eq : splitChild? row12112Orientation.signs box12112_29_gram208_run0 0 0 3 6 (-2111913671677) true = box12112_29_gram208_right := by decide +kernel

def box12112_29_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram208_left.bind (run row12112Orientation.signs 5 0x72635163516265326132))).map Grid.toRows)
def box12112_29_gram209_run0 : Option (Grid 12) := box12112_29_gram209_run0Rows.map Grid.ofRows
theorem box12112_29_gram209_run0_eq : (box12112_29_gram208_left.bind (run row12112Orientation.signs 5 0x72635163516265326132)) = box12112_29_gram209_run0 := by decide +kernel

theorem box12112_29_gram209_run : box12112_29_gram208_left.bind (run row12112Orientation.signs 5 0x72635163516265326132) = box12112_29_gram209_run0 :=
  box12112_29_gram209_run0_eq

def box12112_29_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram209_run0 0 0 2 8 (-141828560338007) false).map Grid.toRows)
def box12112_29_gram209_left : Option (Grid 12) := box12112_29_gram209_leftRows.map Grid.ofRows
theorem box12112_29_gram209_left_eq : splitChild? row12112Orientation.signs box12112_29_gram209_run0 0 0 2 8 (-141828560338007) false = box12112_29_gram209_left := by decide +kernel

def box12112_29_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram209_run0 0 0 2 8 (-141828560338007) true).map Grid.toRows)
def box12112_29_gram209_right : Option (Grid 12) := box12112_29_gram209_rightRows.map Grid.ofRows
theorem box12112_29_gram209_right_eq : splitChild? row12112Orientation.signs box12112_29_gram209_run0 0 0 2 8 (-141828560338007) true = box12112_29_gram209_right := by decide +kernel

theorem box12112_29_gram210_run : box12112_29_gram209_left.bind (run row12112Orientation.signs 0 0x0) = box12112_29_gram209_left :=
  run_from_zero row12112Orientation.signs 0 box12112_29_gram209_left

def box12112_29_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram209_left 0 0 2 3 (41425312911852) false).map Grid.toRows)
def box12112_29_gram210_left : Option (Grid 12) := box12112_29_gram210_leftRows.map Grid.ofRows
theorem box12112_29_gram210_left_eq : splitChild? row12112Orientation.signs box12112_29_gram209_left 0 0 2 3 (41425312911852) false = box12112_29_gram210_left := by decide +kernel

def box12112_29_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram209_left 0 0 2 3 (41425312911852) true).map Grid.toRows)
def box12112_29_gram210_right : Option (Grid 12) := box12112_29_gram210_rightRows.map Grid.ofRows
theorem box12112_29_gram210_right_eq : splitChild? row12112Orientation.signs box12112_29_gram209_left 0 0 2 3 (41425312911852) true = box12112_29_gram210_right := by decide +kernel

def box12112_29_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram210_left.bind (run row12112Orientation.signs 6 0x728575327563763272836532))).map Grid.toRows)
def box12112_29_gram211_run0 : Option (Grid 12) := box12112_29_gram211_run0Rows.map Grid.ofRows
theorem box12112_29_gram211_run0_eq : (box12112_29_gram210_left.bind (run row12112Orientation.signs 6 0x728575327563763272836532)) = box12112_29_gram211_run0 := by decide +kernel

theorem box12112_29_gram211_run : box12112_29_gram210_left.bind (run row12112Orientation.signs 6 0x728575327563763272836532) = box12112_29_gram211_run0 :=
  box12112_29_gram211_run0_eq

def box12112_29_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram211_run0 0 0 3 6 (-13858654528021) false).map Grid.toRows)
def box12112_29_gram211_left : Option (Grid 12) := box12112_29_gram211_leftRows.map Grid.ofRows
theorem box12112_29_gram211_left_eq : splitChild? row12112Orientation.signs box12112_29_gram211_run0 0 0 3 6 (-13858654528021) false = box12112_29_gram211_left := by decide +kernel

def box12112_29_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram211_run0 0 0 3 6 (-13858654528021) true).map Grid.toRows)
def box12112_29_gram211_right : Option (Grid 12) := box12112_29_gram211_rightRows.map Grid.ofRows
theorem box12112_29_gram211_right_eq : splitChild? row12112Orientation.signs box12112_29_gram211_run0 0 0 3 6 (-13858654528021) true = box12112_29_gram211_right := by decide +kernel

def box12112_29_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram208_right.bind (run row12112Orientation.signs 4 0x5163516265326132))).map Grid.toRows)
def box12112_29_gram276_run0 : Option (Grid 12) := box12112_29_gram276_run0Rows.map Grid.ofRows
theorem box12112_29_gram276_run0_eq : (box12112_29_gram208_right.bind (run row12112Orientation.signs 4 0x5163516265326132)) = box12112_29_gram276_run0 := by decide +kernel

theorem box12112_29_gram276_run : box12112_29_gram208_right.bind (run row12112Orientation.signs 4 0x5163516265326132) = box12112_29_gram276_run0 :=
  box12112_29_gram276_run0_eq

def box12112_29_gram276_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram276_run0 0 0 2 8 (-141828560338007) false).map Grid.toRows)
def box12112_29_gram276_left : Option (Grid 12) := box12112_29_gram276_leftRows.map Grid.ofRows
theorem box12112_29_gram276_left_eq : splitChild? row12112Orientation.signs box12112_29_gram276_run0 0 0 2 8 (-141828560338007) false = box12112_29_gram276_left := by decide +kernel

def box12112_29_gram276_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram276_run0 0 0 2 8 (-141828560338007) true).map Grid.toRows)
def box12112_29_gram276_right : Option (Grid 12) := box12112_29_gram276_rightRows.map Grid.ofRows
theorem box12112_29_gram276_right_eq : splitChild? row12112Orientation.signs box12112_29_gram276_run0 0 0 2 8 (-141828560338007) true = box12112_29_gram276_right := by decide +kernel

def box12112_29_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram75_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
def box12112_29_gram381_run0 : Option (Grid 12) := box12112_29_gram381_run0Rows.map Grid.ofRows
theorem box12112_29_gram381_run0_eq : (box12112_29_gram75_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_29_gram381_run0 := by decide +kernel

theorem box12112_29_gram381_run : box12112_29_gram75_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_29_gram381_run0 :=
  box12112_29_gram381_run0_eq

def box12112_29_gram381_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram381_run0 0 0 2 3 (92432675890982) false).map Grid.toRows)
def box12112_29_gram381_left : Option (Grid 12) := box12112_29_gram381_leftRows.map Grid.ofRows
theorem box12112_29_gram381_left_eq : splitChild? row12112Orientation.signs box12112_29_gram381_run0 0 0 2 3 (92432675890982) false = box12112_29_gram381_left := by decide +kernel

def box12112_29_gram381_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram381_run0 0 0 2 3 (92432675890982) true).map Grid.toRows)
def box12112_29_gram381_right : Option (Grid 12) := box12112_29_gram381_rightRows.map Grid.ofRows
theorem box12112_29_gram381_right_eq : splitChild? row12112Orientation.signs box12112_29_gram381_run0 0 0 2 3 (92432675890982) true = box12112_29_gram381_right := by decide +kernel

def box12112_29_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram381_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
def box12112_29_gram382_run0 : Option (Grid 12) := box12112_29_gram382_run0Rows.map Grid.ofRows
theorem box12112_29_gram382_run0_eq : (box12112_29_gram381_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_29_gram382_run0 := by decide +kernel

theorem box12112_29_gram382_run : box12112_29_gram381_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_29_gram382_run0 :=
  box12112_29_gram382_run0_eq

def box12112_29_gram382_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram382_run0 0 0 3 6 (-25605395384364) false).map Grid.toRows)
def box12112_29_gram382_left : Option (Grid 12) := box12112_29_gram382_leftRows.map Grid.ofRows
theorem box12112_29_gram382_left_eq : splitChild? row12112Orientation.signs box12112_29_gram382_run0 0 0 3 6 (-25605395384364) false = box12112_29_gram382_left := by decide +kernel

def box12112_29_gram382_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram382_run0 0 0 3 6 (-25605395384364) true).map Grid.toRows)
def box12112_29_gram382_right : Option (Grid 12) := box12112_29_gram382_rightRows.map Grid.ofRows
theorem box12112_29_gram382_right_eq : splitChild? row12112Orientation.signs box12112_29_gram382_run0 0 0 3 6 (-25605395384364) true = box12112_29_gram382_right := by decide +kernel

def box12112_29_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram382_left.bind (run row12112Orientation.signs 2 0xb2637263))).map Grid.toRows)
def box12112_29_gram383_run0 : Option (Grid 12) := box12112_29_gram383_run0Rows.map Grid.ofRows
theorem box12112_29_gram383_run0_eq : (box12112_29_gram382_left.bind (run row12112Orientation.signs 2 0xb2637263)) = box12112_29_gram383_run0 := by decide +kernel

theorem box12112_29_gram383_run : box12112_29_gram382_left.bind (run row12112Orientation.signs 2 0xb2637263) = box12112_29_gram383_run0 :=
  box12112_29_gram383_run0_eq

def box12112_29_gram383_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram383_run0 0 0 2 8 (-74327698933507) false).map Grid.toRows)
def box12112_29_gram383_left : Option (Grid 12) := box12112_29_gram383_leftRows.map Grid.ofRows
theorem box12112_29_gram383_left_eq : splitChild? row12112Orientation.signs box12112_29_gram383_run0 0 0 2 8 (-74327698933507) false = box12112_29_gram383_left := by decide +kernel

def box12112_29_gram383_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram383_run0 0 0 2 8 (-74327698933507) true).map Grid.toRows)
def box12112_29_gram383_right : Option (Grid 12) := box12112_29_gram383_rightRows.map Grid.ofRows
theorem box12112_29_gram383_right_eq : splitChild? row12112Orientation.signs box12112_29_gram383_run0 0 0 2 8 (-74327698933507) true = box12112_29_gram383_right := by decide +kernel

theorem box12112_29_gram384_run : box12112_29_gram383_left.bind (run row12112Orientation.signs 0 0x0) = box12112_29_gram383_left :=
  run_from_zero row12112Orientation.signs 0 box12112_29_gram383_left

def box12112_29_gram384_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram383_left 0 0 2 3 (60879900277411) false).map Grid.toRows)
def box12112_29_gram384_left : Option (Grid 12) := box12112_29_gram384_leftRows.map Grid.ofRows
theorem box12112_29_gram384_left_eq : splitChild? row12112Orientation.signs box12112_29_gram383_left 0 0 2 3 (60879900277411) false = box12112_29_gram384_left := by decide +kernel

def box12112_29_gram384_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram383_left 0 0 2 3 (60879900277411) true).map Grid.toRows)
def box12112_29_gram384_right : Option (Grid 12) := box12112_29_gram384_rightRows.map Grid.ofRows
theorem box12112_29_gram384_right_eq : splitChild? row12112Orientation.signs box12112_29_gram383_left 0 0 2 3 (60879900277411) true = box12112_29_gram384_right := by decide +kernel

def box12112_29_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram384_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
def box12112_29_gram385_run0 : Option (Grid 12) := box12112_29_gram385_run0Rows.map Grid.ofRows
theorem box12112_29_gram385_run0_eq : (box12112_29_gram384_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_29_gram385_run0 := by decide +kernel

theorem box12112_29_gram385_run : box12112_29_gram384_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_29_gram385_run0 :=
  box12112_29_gram385_run0_eq

def box12112_29_gram385_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram385_run0 0 0 3 6 (-49098877097051) false).map Grid.toRows)
def box12112_29_gram385_left : Option (Grid 12) := box12112_29_gram385_leftRows.map Grid.ofRows
theorem box12112_29_gram385_left_eq : splitChild? row12112Orientation.signs box12112_29_gram385_run0 0 0 3 6 (-49098877097051) false = box12112_29_gram385_left := by decide +kernel

def box12112_29_gram385_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram385_run0 0 0 3 6 (-49098877097051) true).map Grid.toRows)
def box12112_29_gram385_right : Option (Grid 12) := box12112_29_gram385_rightRows.map Grid.ofRows
theorem box12112_29_gram385_right_eq : splitChild? row12112Orientation.signs box12112_29_gram385_run0 0 0 3 6 (-49098877097051) true = box12112_29_gram385_right := by decide +kernel

def box12112_29_gram506_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram382_right.bind (run row12112Orientation.signs 2 0x65326130))).map Grid.toRows)
def box12112_29_gram506_run0 : Option (Grid 12) := box12112_29_gram506_run0Rows.map Grid.ofRows
theorem box12112_29_gram506_run0_eq : (box12112_29_gram382_right.bind (run row12112Orientation.signs 2 0x65326130)) = box12112_29_gram506_run0 := by decide +kernel

theorem box12112_29_gram506_run : box12112_29_gram382_right.bind (run row12112Orientation.signs 2 0x65326130) = box12112_29_gram506_run0 :=
  box12112_29_gram506_run0_eq

def box12112_29_gram506_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram506_run0 0 0 2 8 (-74327698933507) false).map Grid.toRows)
def box12112_29_gram506_left : Option (Grid 12) := box12112_29_gram506_leftRows.map Grid.ofRows
theorem box12112_29_gram506_left_eq : splitChild? row12112Orientation.signs box12112_29_gram506_run0 0 0 2 8 (-74327698933507) false = box12112_29_gram506_left := by decide +kernel

def box12112_29_gram506_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram506_run0 0 0 2 8 (-74327698933507) true).map Grid.toRows)
def box12112_29_gram506_right : Option (Grid 12) := box12112_29_gram506_rightRows.map Grid.ofRows
theorem box12112_29_gram506_right_eq : splitChild? row12112Orientation.signs box12112_29_gram506_run0 0 0 2 8 (-74327698933507) true = box12112_29_gram506_right := by decide +kernel

theorem box12112_29_gram507_run : box12112_29_gram506_left.bind (run row12112Orientation.signs 0 0x0) = box12112_29_gram506_left :=
  run_from_zero row12112Orientation.signs 0 box12112_29_gram506_left

def box12112_29_gram507_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram506_left 0 0 2 3 (60879900277411) false).map Grid.toRows)
def box12112_29_gram507_left : Option (Grid 12) := box12112_29_gram507_leftRows.map Grid.ofRows
theorem box12112_29_gram507_left_eq : splitChild? row12112Orientation.signs box12112_29_gram506_left 0 0 2 3 (60879900277411) false = box12112_29_gram507_left := by decide +kernel

def box12112_29_gram507_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram506_left 0 0 2 3 (60879900277411) true).map Grid.toRows)
def box12112_29_gram507_right : Option (Grid 12) := box12112_29_gram507_rightRows.map Grid.ofRows
theorem box12112_29_gram507_right_eq : splitChild? row12112Orientation.signs box12112_29_gram506_left 0 0 2 3 (60879900277411) true = box12112_29_gram507_right := by decide +kernel

theorem box12112_29_gram531_run : box12112_29_gram507_right.bind (run row12112Orientation.signs 0 0x0) = box12112_29_gram507_right :=
  run_from_zero row12112Orientation.signs 0 box12112_29_gram507_right

def box12112_29_gram531_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram507_right 0 0 3 6 (-2111913671677) false).map Grid.toRows)
def box12112_29_gram531_left : Option (Grid 12) := box12112_29_gram531_leftRows.map Grid.ofRows
theorem box12112_29_gram531_left_eq : splitChild? row12112Orientation.signs box12112_29_gram507_right 0 0 3 6 (-2111913671677) false = box12112_29_gram531_left := by decide +kernel

def box12112_29_gram531_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram507_right 0 0 3 6 (-2111913671677) true).map Grid.toRows)
def box12112_29_gram531_right : Option (Grid 12) := box12112_29_gram531_rightRows.map Grid.ofRows
theorem box12112_29_gram531_right_eq : splitChild? row12112Orientation.signs box12112_29_gram507_right 0 0 3 6 (-2111913671677) true = box12112_29_gram531_right := by decide +kernel

def box12112_29_gram585_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram531_right.bind (run row12112Orientation.signs 4 0x5120506365326032))).map Grid.toRows)
def box12112_29_gram585_run0 : Option (Grid 12) := box12112_29_gram585_run0Rows.map Grid.ofRows
theorem box12112_29_gram585_run0_eq : (box12112_29_gram531_right.bind (run row12112Orientation.signs 4 0x5120506365326032)) = box12112_29_gram585_run0 := by decide +kernel

theorem box12112_29_gram585_run : box12112_29_gram531_right.bind (run row12112Orientation.signs 4 0x5120506365326032) = box12112_29_gram585_run0 :=
  box12112_29_gram585_run0_eq

def box12112_29_gram585_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram585_run0 0 0 2 8 (-96827986068340) false).map Grid.toRows)
def box12112_29_gram585_left : Option (Grid 12) := box12112_29_gram585_leftRows.map Grid.ofRows
theorem box12112_29_gram585_left_eq : splitChild? row12112Orientation.signs box12112_29_gram585_run0 0 0 2 8 (-96827986068340) false = box12112_29_gram585_left := by decide +kernel

def box12112_29_gram585_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram585_run0 0 0 2 8 (-96827986068340) true).map Grid.toRows)
def box12112_29_gram585_right : Option (Grid 12) := box12112_29_gram585_rightRows.map Grid.ofRows
theorem box12112_29_gram585_right_eq : splitChild? row12112Orientation.signs box12112_29_gram585_run0 0 0 2 8 (-96827986068340) true = box12112_29_gram585_right := by decide +kernel

theorem box12112_29_gram680_run : box12112_29_gram0_right.bind (run row12112Orientation.signs 0 0x0) = box12112_29_gram0_right :=
  run_from_zero row12112Orientation.signs 0 box12112_29_gram0_right

def box12112_29_gram680_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram0_right 0 0 3 6 (115355494891758) false).map Grid.toRows)
def box12112_29_gram680_left : Option (Grid 12) := box12112_29_gram680_leftRows.map Grid.ofRows
theorem box12112_29_gram680_left_eq : splitChild? row12112Orientation.signs box12112_29_gram0_right 0 0 3 6 (115355494891758) false = box12112_29_gram680_left := by decide +kernel

def box12112_29_gram680_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram0_right 0 0 3 6 (115355494891758) true).map Grid.toRows)
def box12112_29_gram680_right : Option (Grid 12) := box12112_29_gram680_rightRows.map Grid.ofRows
theorem box12112_29_gram680_right_eq : splitChild? row12112Orientation.signs box12112_29_gram0_right 0 0 3 6 (115355494891758) true = box12112_29_gram680_right := by decide +kernel

theorem box12112_29_gram681_run : box12112_29_gram680_left.bind (run row12112Orientation.signs 0 0x0) = box12112_29_gram680_left :=
  run_from_zero row12112Orientation.signs 0 box12112_29_gram680_left

def box12112_29_gram681_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram680_left 0 0 2 8 (-119328273203173) false).map Grid.toRows)
def box12112_29_gram681_left : Option (Grid 12) := box12112_29_gram681_leftRows.map Grid.ofRows
theorem box12112_29_gram681_left_eq : splitChild? row12112Orientation.signs box12112_29_gram680_left 0 0 2 8 (-119328273203173) false = box12112_29_gram681_left := by decide +kernel

def box12112_29_gram681_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram680_left 0 0 2 8 (-119328273203173) true).map Grid.toRows)
def box12112_29_gram681_right : Option (Grid 12) := box12112_29_gram681_rightRows.map Grid.ofRows
theorem box12112_29_gram681_right_eq : splitChild? row12112Orientation.signs box12112_29_gram680_left 0 0 2 8 (-119328273203173) true = box12112_29_gram681_right := by decide +kernel

def box12112_29_gram682_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram681_left.bind (run row12112Orientation.signs 1 0x3280))).map Grid.toRows)
def box12112_29_gram682_run0 : Option (Grid 12) := box12112_29_gram682_run0Rows.map Grid.ofRows
theorem box12112_29_gram682_run0_eq : (box12112_29_gram681_left.bind (run row12112Orientation.signs 1 0x3280)) = box12112_29_gram682_run0 := by decide +kernel

theorem box12112_29_gram682_run : box12112_29_gram681_left.bind (run row12112Orientation.signs 1 0x3280) = box12112_29_gram682_run0 :=
  box12112_29_gram682_run0_eq

def box12112_29_gram682_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram682_run0 0 0 2 3 (77719877655891) false).map Grid.toRows)
def box12112_29_gram682_left : Option (Grid 12) := box12112_29_gram682_leftRows.map Grid.ofRows
theorem box12112_29_gram682_left_eq : splitChild? row12112Orientation.signs box12112_29_gram682_run0 0 0 2 3 (77719877655891) false = box12112_29_gram682_left := by decide +kernel

def box12112_29_gram682_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram682_run0 0 0 2 3 (77719877655891) true).map Grid.toRows)
def box12112_29_gram682_right : Option (Grid 12) := box12112_29_gram682_rightRows.map Grid.ofRows
theorem box12112_29_gram682_right_eq : splitChild? row12112Orientation.signs box12112_29_gram682_run0 0 0 2 3 (77719877655891) true = box12112_29_gram682_right := by decide +kernel

theorem box12112_29_gram683_run : box12112_29_gram682_left.bind (run row12112Orientation.signs 0 0x0) = box12112_29_gram682_left :=
  run_from_zero row12112Orientation.signs 0 box12112_29_gram682_left

def box12112_29_gram683_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram682_left 0 0 3 6 (68368531466384) false).map Grid.toRows)
def box12112_29_gram683_left : Option (Grid 12) := box12112_29_gram683_leftRows.map Grid.ofRows
theorem box12112_29_gram683_left_eq : splitChild? row12112Orientation.signs box12112_29_gram682_left 0 0 3 6 (68368531466384) false = box12112_29_gram683_left := by decide +kernel

def box12112_29_gram683_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram682_left 0 0 3 6 (68368531466384) true).map Grid.toRows)
def box12112_29_gram683_right : Option (Grid 12) := box12112_29_gram683_rightRows.map Grid.ofRows
theorem box12112_29_gram683_right_eq : splitChild? row12112Orientation.signs box12112_29_gram682_left 0 0 3 6 (68368531466384) true = box12112_29_gram683_right := by decide +kernel

def box12112_29_gram684_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram683_left.bind (run row12112Orientation.signs 3 0x613086736032))).map Grid.toRows)
def box12112_29_gram684_run0 : Option (Grid 12) := box12112_29_gram684_run0Rows.map Grid.ofRows
theorem box12112_29_gram684_run0_eq : (box12112_29_gram683_left.bind (run row12112Orientation.signs 3 0x613086736032)) = box12112_29_gram684_run0 := by decide +kernel

theorem box12112_29_gram684_run : box12112_29_gram683_left.bind (run row12112Orientation.signs 3 0x613086736032) = box12112_29_gram684_run0 :=
  box12112_29_gram684_run0_eq

def box12112_29_gram684_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram684_run0 0 0 2 8 (-164328847472840) false).map Grid.toRows)
def box12112_29_gram684_left : Option (Grid 12) := box12112_29_gram684_leftRows.map Grid.ofRows
theorem box12112_29_gram684_left_eq : splitChild? row12112Orientation.signs box12112_29_gram684_run0 0 0 2 8 (-164328847472840) false = box12112_29_gram684_left := by decide +kernel

def box12112_29_gram684_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram684_run0 0 0 2 8 (-164328847472840) true).map Grid.toRows)
def box12112_29_gram684_right : Option (Grid 12) := box12112_29_gram684_rightRows.map Grid.ofRows
theorem box12112_29_gram684_right_eq : splitChild? row12112Orientation.signs box12112_29_gram684_run0 0 0 2 8 (-164328847472840) true = box12112_29_gram684_right := by decide +kernel

theorem box12112_29_gram696_run : box12112_29_gram684_right.bind (run row12112Orientation.signs 0 0x0) = box12112_29_gram684_right :=
  run_from_zero row12112Orientation.signs 0 box12112_29_gram684_right

def box12112_29_gram696_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram684_right 0 0 2 3 (53523501159865) false).map Grid.toRows)
def box12112_29_gram696_left : Option (Grid 12) := box12112_29_gram696_leftRows.map Grid.ofRows
theorem box12112_29_gram696_left_eq : splitChild? row12112Orientation.signs box12112_29_gram684_right 0 0 2 3 (53523501159865) false = box12112_29_gram696_left := by decide +kernel

def box12112_29_gram696_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram684_right 0 0 2 3 (53523501159865) true).map Grid.toRows)
def box12112_29_gram696_right : Option (Grid 12) := box12112_29_gram696_rightRows.map Grid.ofRows
theorem box12112_29_gram696_right_eq : splitChild? row12112Orientation.signs box12112_29_gram684_right 0 0 2 3 (53523501159865) true = box12112_29_gram696_right := by decide +kernel

def box12112_29_gram697_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram696_left.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
def box12112_29_gram697_run0 : Option (Grid 12) := box12112_29_gram697_run0Rows.map Grid.ofRows
theorem box12112_29_gram697_run0_eq : (box12112_29_gram696_left.bind (run row12112Orientation.signs 1 0x2130)) = box12112_29_gram697_run0 := by decide +kernel

theorem box12112_29_gram697_run : box12112_29_gram696_left.bind (run row12112Orientation.signs 1 0x2130) = box12112_29_gram697_run0 :=
  box12112_29_gram697_run0_eq

def box12112_29_gram697_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram697_run0 0 0 3 6 (44875049753697) false).map Grid.toRows)
def box12112_29_gram697_left : Option (Grid 12) := box12112_29_gram697_leftRows.map Grid.ofRows
theorem box12112_29_gram697_left_eq : splitChild? row12112Orientation.signs box12112_29_gram697_run0 0 0 3 6 (44875049753697) false = box12112_29_gram697_left := by decide +kernel

def box12112_29_gram697_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram697_run0 0 0 3 6 (44875049753697) true).map Grid.toRows)
def box12112_29_gram697_right : Option (Grid 12) := box12112_29_gram697_rightRows.map Grid.ofRows
theorem box12112_29_gram697_right_eq : splitChild? row12112Orientation.signs box12112_29_gram697_run0 0 0 3 6 (44875049753697) true = box12112_29_gram697_right := by decide +kernel

def box12112_29_gram698_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram697_left.bind (run row12112Orientation.signs 5 0x75637683516265326132))).map Grid.toRows)
def box12112_29_gram698_run0 : Option (Grid 12) := box12112_29_gram698_run0Rows.map Grid.ofRows
theorem box12112_29_gram698_run0_eq : (box12112_29_gram697_left.bind (run row12112Orientation.signs 5 0x75637683516265326132)) = box12112_29_gram698_run0 := by decide +kernel

theorem box12112_29_gram698_run : box12112_29_gram697_left.bind (run row12112Orientation.signs 5 0x75637683516265326132) = box12112_29_gram698_run0 :=
  box12112_29_gram698_run0_eq

def box12112_29_gram698_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram698_run0 0 0 2 8 (-141828560338007) false).map Grid.toRows)
def box12112_29_gram698_left : Option (Grid 12) := box12112_29_gram698_leftRows.map Grid.ofRows
theorem box12112_29_gram698_left_eq : splitChild? row12112Orientation.signs box12112_29_gram698_run0 0 0 2 8 (-141828560338007) false = box12112_29_gram698_left := by decide +kernel

def box12112_29_gram698_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram698_run0 0 0 2 8 (-141828560338007) true).map Grid.toRows)
def box12112_29_gram698_right : Option (Grid 12) := box12112_29_gram698_rightRows.map Grid.ofRows
theorem box12112_29_gram698_right_eq : splitChild? row12112Orientation.signs box12112_29_gram698_run0 0 0 2 8 (-141828560338007) true = box12112_29_gram698_right := by decide +kernel

def box12112_29_gram741_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram697_right.bind (run row12112Orientation.signs 8 0x756372637683b2635163516265326132))).map Grid.toRows)
def box12112_29_gram741_run0 : Option (Grid 12) := box12112_29_gram741_run0Rows.map Grid.ofRows
theorem box12112_29_gram741_run0_eq : (box12112_29_gram697_right.bind (run row12112Orientation.signs 8 0x756372637683b2635163516265326132)) = box12112_29_gram741_run0 := by decide +kernel

theorem box12112_29_gram741_run : box12112_29_gram697_right.bind (run row12112Orientation.signs 8 0x756372637683b2635163516265326132) = box12112_29_gram741_run0 :=
  box12112_29_gram741_run0_eq

def box12112_29_gram741_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram741_run0 0 0 2 8 (-141828560338007) false).map Grid.toRows)
def box12112_29_gram741_left : Option (Grid 12) := box12112_29_gram741_leftRows.map Grid.ofRows
theorem box12112_29_gram741_left_eq : splitChild? row12112Orientation.signs box12112_29_gram741_run0 0 0 2 8 (-141828560338007) false = box12112_29_gram741_left := by decide +kernel

def box12112_29_gram741_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram741_run0 0 0 2 8 (-141828560338007) true).map Grid.toRows)
def box12112_29_gram741_right : Option (Grid 12) := box12112_29_gram741_rightRows.map Grid.ofRows
theorem box12112_29_gram741_right_eq : splitChild? row12112Orientation.signs box12112_29_gram741_run0 0 0 2 8 (-141828560338007) true = box12112_29_gram741_right := by decide +kernel

def box12112_29_gram780_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram696_right.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
def box12112_29_gram780_run0 : Option (Grid 12) := box12112_29_gram780_run0Rows.map Grid.ofRows
theorem box12112_29_gram780_run0_eq : (box12112_29_gram696_right.bind (run row12112Orientation.signs 1 0x2130)) = box12112_29_gram780_run0 := by decide +kernel

theorem box12112_29_gram780_run : box12112_29_gram696_right.bind (run row12112Orientation.signs 1 0x2130) = box12112_29_gram780_run0 :=
  box12112_29_gram780_run0_eq

def box12112_29_gram780_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram780_run0 0 0 3 6 (44875049753697) false).map Grid.toRows)
def box12112_29_gram780_left : Option (Grid 12) := box12112_29_gram780_leftRows.map Grid.ofRows
theorem box12112_29_gram780_left_eq : splitChild? row12112Orientation.signs box12112_29_gram780_run0 0 0 3 6 (44875049753697) false = box12112_29_gram780_left := by decide +kernel

def box12112_29_gram780_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram780_run0 0 0 3 6 (44875049753697) true).map Grid.toRows)
def box12112_29_gram780_right : Option (Grid 12) := box12112_29_gram780_rightRows.map Grid.ofRows
theorem box12112_29_gram780_right_eq : splitChild? row12112Orientation.signs box12112_29_gram780_run0 0 0 3 6 (44875049753697) true = box12112_29_gram780_right := by decide +kernel

def box12112_29_gram851_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram683_right.bind (run row12112Orientation.signs 1 0x6130))).map Grid.toRows)
def box12112_29_gram851_run0 : Option (Grid 12) := box12112_29_gram851_run0Rows.map Grid.ofRows
theorem box12112_29_gram851_run0_eq : (box12112_29_gram683_right.bind (run row12112Orientation.signs 1 0x6130)) = box12112_29_gram851_run0 := by decide +kernel

theorem box12112_29_gram851_run : box12112_29_gram683_right.bind (run row12112Orientation.signs 1 0x6130) = box12112_29_gram851_run0 :=
  box12112_29_gram851_run0_eq

def box12112_29_gram851_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram851_run0 0 0 2 8 (-164328847472840) false).map Grid.toRows)
def box12112_29_gram851_left : Option (Grid 12) := box12112_29_gram851_leftRows.map Grid.ofRows
theorem box12112_29_gram851_left_eq : splitChild? row12112Orientation.signs box12112_29_gram851_run0 0 0 2 8 (-164328847472840) false = box12112_29_gram851_left := by decide +kernel

def box12112_29_gram851_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram851_run0 0 0 2 8 (-164328847472840) true).map Grid.toRows)
def box12112_29_gram851_right : Option (Grid 12) := box12112_29_gram851_rightRows.map Grid.ofRows
theorem box12112_29_gram851_right_eq : splitChild? row12112Orientation.signs box12112_29_gram851_run0 0 0 2 8 (-164328847472840) true = box12112_29_gram851_right := by decide +kernel

def box12112_29_gram859_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram851_right.bind (run row12112Orientation.signs 1 0x6582))).map Grid.toRows)
def box12112_29_gram859_run0 : Option (Grid 12) := box12112_29_gram859_run0Rows.map Grid.ofRows
theorem box12112_29_gram859_run0_eq : (box12112_29_gram851_right.bind (run row12112Orientation.signs 1 0x6582)) = box12112_29_gram859_run0 := by decide +kernel

theorem box12112_29_gram859_run : box12112_29_gram851_right.bind (run row12112Orientation.signs 1 0x6582) = box12112_29_gram859_run0 :=
  box12112_29_gram859_run0_eq

def box12112_29_gram859_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram859_run0 0 0 2 3 (53523501159865) false).map Grid.toRows)
def box12112_29_gram859_left : Option (Grid 12) := box12112_29_gram859_leftRows.map Grid.ofRows
theorem box12112_29_gram859_left_eq : splitChild? row12112Orientation.signs box12112_29_gram859_run0 0 0 2 3 (53523501159865) false = box12112_29_gram859_left := by decide +kernel

def box12112_29_gram859_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram859_run0 0 0 2 3 (53523501159865) true).map Grid.toRows)
def box12112_29_gram859_right : Option (Grid 12) := box12112_29_gram859_rightRows.map Grid.ofRows
theorem box12112_29_gram859_right_eq : splitChild? row12112Orientation.signs box12112_29_gram859_run0 0 0 2 3 (53523501159865) true = box12112_29_gram859_right := by decide +kernel

def box12112_29_gram875_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram859_right.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
def box12112_29_gram875_run0 : Option (Grid 12) := box12112_29_gram875_run0Rows.map Grid.ofRows
theorem box12112_29_gram875_run0_eq : (box12112_29_gram859_right.bind (run row12112Orientation.signs 1 0x2130)) = box12112_29_gram875_run0 := by decide +kernel

theorem box12112_29_gram875_run : box12112_29_gram859_right.bind (run row12112Orientation.signs 1 0x2130) = box12112_29_gram875_run0 :=
  box12112_29_gram875_run0_eq

def box12112_29_gram875_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram875_run0 0 0 3 6 (91862013179071) false).map Grid.toRows)
def box12112_29_gram875_left : Option (Grid 12) := box12112_29_gram875_leftRows.map Grid.ofRows
theorem box12112_29_gram875_left_eq : splitChild? row12112Orientation.signs box12112_29_gram875_run0 0 0 3 6 (91862013179071) false = box12112_29_gram875_left := by decide +kernel

def box12112_29_gram875_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram875_run0 0 0 3 6 (91862013179071) true).map Grid.toRows)
def box12112_29_gram875_right : Option (Grid 12) := box12112_29_gram875_rightRows.map Grid.ofRows
theorem box12112_29_gram875_right_eq : splitChild? row12112Orientation.signs box12112_29_gram875_run0 0 0 3 6 (91862013179071) true = box12112_29_gram875_right := by decide +kernel

def box12112_29_gram961_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram681_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
def box12112_29_gram961_run0 : Option (Grid 12) := box12112_29_gram961_run0Rows.map Grid.ofRows
theorem box12112_29_gram961_run0_eq : (box12112_29_gram681_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_29_gram961_run0 := by decide +kernel

theorem box12112_29_gram961_run : box12112_29_gram681_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_29_gram961_run0 :=
  box12112_29_gram961_run0_eq

def box12112_29_gram961_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram961_run0 0 0 2 3 (92604431961133) false).map Grid.toRows)
def box12112_29_gram961_left : Option (Grid 12) := box12112_29_gram961_leftRows.map Grid.ofRows
theorem box12112_29_gram961_left_eq : splitChild? row12112Orientation.signs box12112_29_gram961_run0 0 0 2 3 (92604431961133) false = box12112_29_gram961_left := by decide +kernel

def box12112_29_gram961_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram961_run0 0 0 2 3 (92604431961133) true).map Grid.toRows)
def box12112_29_gram961_right : Option (Grid 12) := box12112_29_gram961_rightRows.map Grid.ofRows
theorem box12112_29_gram961_right_eq : splitChild? row12112Orientation.signs box12112_29_gram961_run0 0 0 2 3 (92604431961133) true = box12112_29_gram961_right := by decide +kernel

theorem box12112_29_gram962_run : box12112_29_gram961_left.bind (run row12112Orientation.signs 0 0x0) = box12112_29_gram961_left :=
  run_from_zero row12112Orientation.signs 0 box12112_29_gram961_left

def box12112_29_gram962_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram961_left 0 0 3 6 (68368531466384) false).map Grid.toRows)
def box12112_29_gram962_left : Option (Grid 12) := box12112_29_gram962_leftRows.map Grid.ofRows
theorem box12112_29_gram962_left_eq : splitChild? row12112Orientation.signs box12112_29_gram961_left 0 0 3 6 (68368531466384) false = box12112_29_gram962_left := by decide +kernel

def box12112_29_gram962_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram961_left 0 0 3 6 (68368531466384) true).map Grid.toRows)
def box12112_29_gram962_right : Option (Grid 12) := box12112_29_gram962_rightRows.map Grid.ofRows
theorem box12112_29_gram962_right_eq : splitChild? row12112Orientation.signs box12112_29_gram961_left 0 0 3 6 (68368531466384) true = box12112_29_gram962_right := by decide +kernel

def box12112_29_gram963_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram962_left.bind (run row12112Orientation.signs 2 0x61306032))).map Grid.toRows)
def box12112_29_gram963_run0 : Option (Grid 12) := box12112_29_gram963_run0Rows.map Grid.ofRows
theorem box12112_29_gram963_run0_eq : (box12112_29_gram962_left.bind (run row12112Orientation.signs 2 0x61306032)) = box12112_29_gram963_run0 := by decide +kernel

theorem box12112_29_gram963_run : box12112_29_gram962_left.bind (run row12112Orientation.signs 2 0x61306032) = box12112_29_gram963_run0 :=
  box12112_29_gram963_run0_eq

def box12112_29_gram963_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram963_run0 0 0 2 8 (-74327698933507) false).map Grid.toRows)
def box12112_29_gram963_left : Option (Grid 12) := box12112_29_gram963_leftRows.map Grid.ofRows
theorem box12112_29_gram963_left_eq : splitChild? row12112Orientation.signs box12112_29_gram963_run0 0 0 2 8 (-74327698933507) false = box12112_29_gram963_left := by decide +kernel

def box12112_29_gram963_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram963_run0 0 0 2 8 (-74327698933507) true).map Grid.toRows)
def box12112_29_gram963_right : Option (Grid 12) := box12112_29_gram963_rightRows.map Grid.ofRows
theorem box12112_29_gram963_right_eq : splitChild? row12112Orientation.signs box12112_29_gram963_run0 0 0 2 8 (-74327698933507) true = box12112_29_gram963_right := by decide +kernel

theorem box12112_29_gram964_run : box12112_29_gram963_left.bind (run row12112Orientation.signs 0 0x0) = box12112_29_gram963_left :=
  run_from_zero row12112Orientation.signs 0 box12112_29_gram963_left

def box12112_29_gram964_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram963_left 0 0 2 3 (60965778312486) false).map Grid.toRows)
def box12112_29_gram964_left : Option (Grid 12) := box12112_29_gram964_leftRows.map Grid.ofRows
theorem box12112_29_gram964_left_eq : splitChild? row12112Orientation.signs box12112_29_gram963_left 0 0 2 3 (60965778312486) false = box12112_29_gram964_left := by decide +kernel

def box12112_29_gram964_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram963_left 0 0 2 3 (60965778312486) true).map Grid.toRows)
def box12112_29_gram964_right : Option (Grid 12) := box12112_29_gram964_rightRows.map Grid.ofRows
theorem box12112_29_gram964_right_eq : splitChild? row12112Orientation.signs box12112_29_gram963_left 0 0 2 3 (60965778312486) true = box12112_29_gram964_right := by decide +kernel

theorem box12112_29_gram974_run : box12112_29_gram964_right.bind (run row12112Orientation.signs 0 0x0) = box12112_29_gram964_right :=
  run_from_zero row12112Orientation.signs 0 box12112_29_gram964_right

def box12112_29_gram974_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram964_right 0 0 3 6 (44875049753697) false).map Grid.toRows)
def box12112_29_gram974_left : Option (Grid 12) := box12112_29_gram974_leftRows.map Grid.ofRows
theorem box12112_29_gram974_left_eq : splitChild? row12112Orientation.signs box12112_29_gram964_right 0 0 3 6 (44875049753697) false = box12112_29_gram974_left := by decide +kernel

def box12112_29_gram974_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram964_right 0 0 3 6 (44875049753697) true).map Grid.toRows)
def box12112_29_gram974_right : Option (Grid 12) := box12112_29_gram974_rightRows.map Grid.ofRows
theorem box12112_29_gram974_right_eq : splitChild? row12112Orientation.signs box12112_29_gram964_right 0 0 3 6 (44875049753697) true = box12112_29_gram974_right := by decide +kernel

def box12112_29_gram1068_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram962_right.bind (run row12112Orientation.signs 2 0x61308673))).map Grid.toRows)
def box12112_29_gram1068_run0 : Option (Grid 12) := box12112_29_gram1068_run0Rows.map Grid.ofRows
theorem box12112_29_gram1068_run0_eq : (box12112_29_gram962_right.bind (run row12112Orientation.signs 2 0x61308673)) = box12112_29_gram1068_run0 := by decide +kernel

theorem box12112_29_gram1068_run : box12112_29_gram962_right.bind (run row12112Orientation.signs 2 0x61308673) = box12112_29_gram1068_run0 :=
  box12112_29_gram1068_run0_eq

def box12112_29_gram1068_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1068_run0 0 0 2 8 (-74327698933507) false).map Grid.toRows)
def box12112_29_gram1068_left : Option (Grid 12) := box12112_29_gram1068_leftRows.map Grid.ofRows
theorem box12112_29_gram1068_left_eq : splitChild? row12112Orientation.signs box12112_29_gram1068_run0 0 0 2 8 (-74327698933507) false = box12112_29_gram1068_left := by decide +kernel

def box12112_29_gram1068_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1068_run0 0 0 2 8 (-74327698933507) true).map Grid.toRows)
def box12112_29_gram1068_right : Option (Grid 12) := box12112_29_gram1068_rightRows.map Grid.ofRows
theorem box12112_29_gram1068_right_eq : splitChild? row12112Orientation.signs box12112_29_gram1068_run0 0 0 2 8 (-74327698933507) true = box12112_29_gram1068_right := by decide +kernel

def box12112_29_gram1069_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1068_left.bind (run row12112Orientation.signs 1 0x6582))).map Grid.toRows)
def box12112_29_gram1069_run0 : Option (Grid 12) := box12112_29_gram1069_run0Rows.map Grid.ofRows
theorem box12112_29_gram1069_run0_eq : (box12112_29_gram1068_left.bind (run row12112Orientation.signs 1 0x6582)) = box12112_29_gram1069_run0 := by decide +kernel

theorem box12112_29_gram1069_run : box12112_29_gram1068_left.bind (run row12112Orientation.signs 1 0x6582) = box12112_29_gram1069_run0 :=
  box12112_29_gram1069_run0_eq

def box12112_29_gram1069_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1069_run0 0 0 2 3 (60965778312486) false).map Grid.toRows)
def box12112_29_gram1069_left : Option (Grid 12) := box12112_29_gram1069_leftRows.map Grid.ofRows
theorem box12112_29_gram1069_left_eq : splitChild? row12112Orientation.signs box12112_29_gram1069_run0 0 0 2 3 (60965778312486) false = box12112_29_gram1069_left := by decide +kernel

def box12112_29_gram1069_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1069_run0 0 0 2 3 (60965778312486) true).map Grid.toRows)
def box12112_29_gram1069_right : Option (Grid 12) := box12112_29_gram1069_rightRows.map Grid.ofRows
theorem box12112_29_gram1069_right_eq : splitChild? row12112Orientation.signs box12112_29_gram1069_run0 0 0 2 3 (60965778312486) true = box12112_29_gram1069_right := by decide +kernel

def box12112_29_gram1073_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1069_right.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
def box12112_29_gram1073_run0 : Option (Grid 12) := box12112_29_gram1073_run0Rows.map Grid.ofRows
theorem box12112_29_gram1073_run0_eq : (box12112_29_gram1069_right.bind (run row12112Orientation.signs 1 0x2130)) = box12112_29_gram1073_run0 := by decide +kernel

theorem box12112_29_gram1073_run : box12112_29_gram1069_right.bind (run row12112Orientation.signs 1 0x2130) = box12112_29_gram1073_run0 :=
  box12112_29_gram1073_run0_eq

def box12112_29_gram1073_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1073_run0 0 0 3 6 (91862013179071) false).map Grid.toRows)
def box12112_29_gram1073_left : Option (Grid 12) := box12112_29_gram1073_leftRows.map Grid.ofRows
theorem box12112_29_gram1073_left_eq : splitChild? row12112Orientation.signs box12112_29_gram1073_run0 0 0 3 6 (91862013179071) false = box12112_29_gram1073_left := by decide +kernel

def box12112_29_gram1073_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1073_run0 0 0 3 6 (91862013179071) true).map Grid.toRows)
def box12112_29_gram1073_right : Option (Grid 12) := box12112_29_gram1073_rightRows.map Grid.ofRows
theorem box12112_29_gram1073_right_eq : splitChild? row12112Orientation.signs box12112_29_gram1073_run0 0 0 3 6 (91862013179071) true = box12112_29_gram1073_right := by decide +kernel

def box12112_29_gram1180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram680_right.bind (run row12112Orientation.signs 2 0xb3868673))).map Grid.toRows)
def box12112_29_gram1180_run0 : Option (Grid 12) := box12112_29_gram1180_run0Rows.map Grid.ofRows
theorem box12112_29_gram1180_run0_eq : (box12112_29_gram680_right.bind (run row12112Orientation.signs 2 0xb3868673)) = box12112_29_gram1180_run0 := by decide +kernel

theorem box12112_29_gram1180_run : box12112_29_gram680_right.bind (run row12112Orientation.signs 2 0xb3868673) = box12112_29_gram1180_run0 :=
  box12112_29_gram1180_run0_eq

def box12112_29_gram1180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1180_run0 0 0 2 8 (-119328273203173) false).map Grid.toRows)
def box12112_29_gram1180_left : Option (Grid 12) := box12112_29_gram1180_leftRows.map Grid.ofRows
theorem box12112_29_gram1180_left_eq : splitChild? row12112Orientation.signs box12112_29_gram1180_run0 0 0 2 8 (-119328273203173) false = box12112_29_gram1180_left := by decide +kernel

def box12112_29_gram1180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1180_run0 0 0 2 8 (-119328273203173) true).map Grid.toRows)
def box12112_29_gram1180_right : Option (Grid 12) := box12112_29_gram1180_rightRows.map Grid.ofRows
theorem box12112_29_gram1180_right_eq : splitChild? row12112Orientation.signs box12112_29_gram1180_run0 0 0 2 8 (-119328273203173) true = box12112_29_gram1180_right := by decide +kernel

end LinePackings.DirectSubgraphs.Order12StressFaces
