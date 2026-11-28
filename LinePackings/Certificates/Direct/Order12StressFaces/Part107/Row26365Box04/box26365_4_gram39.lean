module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box04.Bounds

/-! # Gram checks for row 26365 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box26365_4_gram39_run : box26365_4_gram1_right.bind (run row26365Orientation.signs 0 0x0) = box26365_4_gram1_right :=
  run_from_zero row26365Orientation.signs 0 box26365_4_gram1_right

private def box26365_4_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_4_gram1_right 0 0 2 9 (-158702531986861) false).map Grid.toRows)
private def box26365_4_gram39_left : Option (Grid 12) := box26365_4_gram39_leftRows.map Grid.ofRows
private theorem box26365_4_gram39_left_eq : splitChild? row26365Orientation.signs box26365_4_gram1_right 0 0 2 9 (-158702531986861) false = box26365_4_gram39_left := by decide +kernel

private def box26365_4_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_4_gram1_right 0 0 2 9 (-158702531986861) true).map Grid.toRows)
private def box26365_4_gram39_right : Option (Grid 12) := box26365_4_gram39_rightRows.map Grid.ofRows
private theorem box26365_4_gram39_right_eq : splitChild? row26365Orientation.signs box26365_4_gram1_right 0 0 2 9 (-158702531986861) true = box26365_4_gram39_right := by decide +kernel

private theorem box26365_4_gram40_run : box26365_4_gram39_left.bind (run row26365Orientation.signs 0 0x0) = box26365_4_gram39_left :=
  run_from_zero row26365Orientation.signs 0 box26365_4_gram39_left

private def box26365_4_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_4_gram39_left 0 0 2 4 (-66385871282248) false).map Grid.toRows)
private def box26365_4_gram40_left : Option (Grid 12) := box26365_4_gram40_leftRows.map Grid.ofRows
private theorem box26365_4_gram40_left_eq : splitChild? row26365Orientation.signs box26365_4_gram39_left 0 0 2 4 (-66385871282248) false = box26365_4_gram40_left := by decide +kernel

private def box26365_4_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_4_gram39_left 0 0 2 4 (-66385871282248) true).map Grid.toRows)
private def box26365_4_gram40_right : Option (Grid 12) := box26365_4_gram40_rightRows.map Grid.ofRows
private theorem box26365_4_gram40_right_eq : splitChild? row26365Orientation.signs box26365_4_gram39_left 0 0 2 4 (-66385871282248) true = box26365_4_gram40_right := by decide +kernel

private def box26365_4_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_4_gram40_left.bind (run row26365Orientation.signs 1 0x8462))).map Grid.toRows)
private def box26365_4_gram41_run0 : Option (Grid 12) := box26365_4_gram41_run0Rows.map Grid.ofRows
private theorem box26365_4_gram41_run0_eq : (box26365_4_gram40_left.bind (run row26365Orientation.signs 1 0x8462)) = box26365_4_gram41_run0 := by decide +kernel

private theorem box26365_4_gram41_run : box26365_4_gram40_left.bind (run row26365Orientation.signs 1 0x8462) = box26365_4_gram41_run0 :=
  box26365_4_gram41_run0_eq

private def box26365_4_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_4_gram41_run0 0 0 2 9 (-182168797330019) false).map Grid.toRows)
private def box26365_4_gram41_left : Option (Grid 12) := box26365_4_gram41_leftRows.map Grid.ofRows
private theorem box26365_4_gram41_left_eq : splitChild? row26365Orientation.signs box26365_4_gram41_run0 0 0 2 9 (-182168797330019) false = box26365_4_gram41_left := by decide +kernel

private def box26365_4_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_4_gram41_run0 0 0 2 9 (-182168797330019) true).map Grid.toRows)
private def box26365_4_gram41_right : Option (Grid 12) := box26365_4_gram41_rightRows.map Grid.ofRows
private theorem box26365_4_gram41_right_eq : splitChild? row26365Orientation.signs box26365_4_gram41_run0 0 0 2 9 (-182168797330019) true = box26365_4_gram41_right := by decide +kernel

private theorem box26365_4_gram42_run : box26365_4_gram41_left.bind (run row26365Orientation.signs 0 0x0) = box26365_4_gram41_left :=
  run_from_zero row26365Orientation.signs 0 box26365_4_gram41_left

private def box26365_4_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_4_gram41_left 0 0 2 4 (-88329819053135) false).map Grid.toRows)
private def box26365_4_gram42_left : Option (Grid 12) := box26365_4_gram42_leftRows.map Grid.ofRows
private theorem box26365_4_gram42_left_eq : splitChild? row26365Orientation.signs box26365_4_gram41_left 0 0 2 4 (-88329819053135) false = box26365_4_gram42_left := by decide +kernel

private def box26365_4_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_4_gram41_left 0 0 2 4 (-88329819053135) true).map Grid.toRows)
private def box26365_4_gram42_right : Option (Grid 12) := box26365_4_gram42_rightRows.map Grid.ofRows
private theorem box26365_4_gram42_right_eq : splitChild? row26365Orientation.signs box26365_4_gram41_left 0 0 2 4 (-88329819053135) true = box26365_4_gram42_right := by decide +kernel

private def box26365_4_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_4_gram42_left.bind (run row26365Orientation.signs 32 0x618585b2b582b53252a1a261b29785a6a186a165b382b97265a1a8218521b98032802180984082408420b287a186a165659352938143b08280426381526180619041a8218460a260216087406340913087206120b287a165a0648064659387b2904260426340b2876074907287427642704274929642))).map Grid.toRows)
private def box26365_4_gram43_run0 : Option (Grid 12) := box26365_4_gram43_run0Rows.map Grid.ofRows
private theorem box26365_4_gram43_run0_eq : (box26365_4_gram42_left.bind (run row26365Orientation.signs 32 0x618585b2b582b53252a1a261b29785a6a186a165b382b97265a1a8218521b98032802180984082408420b287a186a165659352938143b08280426381526180619041a8218460a260216087406340913087206120b287a165a0648064659387b2904260426340b2876074907287427642704274929642)) = box26365_4_gram43_run0 := by decide +kernel

private def box26365_4_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_4_gram43_run0.bind (run row26365Orientation.signs 27 0x618585b2b582b53252a1a261b29785a6a186a165b382b97265a1a8218521b98032802180984082408420b287a186a165659352938143))).map Grid.toRows)
private def box26365_4_gram43_run32 : Option (Grid 12) := box26365_4_gram43_run32Rows.map Grid.ofRows
private theorem box26365_4_gram43_run32_eq : (box26365_4_gram43_run0.bind (run row26365Orientation.signs 27 0x618585b2b582b53252a1a261b29785a6a186a165b382b97265a1a8218521b98032802180984082408420b287a186a165659352938143)) = box26365_4_gram43_run32 := by decide +kernel

private theorem box26365_4_gram43_run : box26365_4_gram42_left.bind (run row26365Orientation.signs 59 0x618585b2b582b53252a1a261b29785a6a186a165b382b97265a1a8218521b98032802180984082408420b287a186a165659352938143b08280426381526180619041a8218460a260216087406340913087206120b287a165a0648064659387b2904260426340b2876074907287427642704274929642) = box26365_4_gram43_run32 :=
  run_from_eq row26365Orientation.signs 32 27 0x618585b2b582b53252a1a261b29785a6a186a165b382b97265a1a8218521b98032802180984082408420b287a186a165659352938143b08280426381526180619041a8218460a260216087406340913087206120b287a165a0648064659387b2904260426340b2876074907287427642704274929642 box26365_4_gram43_run0_eq (box26365_4_gram43_run32_eq)

def box26365_4_gram43 : Tree 12 := .close 59 0x618585b2b582b53252a1a261b29785a6a186a165b382b97265a1a8218521b98032802180984082408420b287a186a165659352938143b08280426381526180619041a8218460a260216087406340913087206120b287a165a0648064659387b2904260426340b2876074907287427642704274929642
private theorem box26365_4_gram43_checked : box26365_4_gram43.checkToFrom row26365Orientation.signs (fun _ => false) box26365_4_gram42_left = true :=
  Tree.checkToFrom_close_eq box26365_4_gram43_run (by decide +kernel)

private def box26365_4_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_4_gram42_right.bind (run row26365Orientation.signs 6 0x824084308420804384628042))).map Grid.toRows)
private def box26365_4_gram44_run0 : Option (Grid 12) := box26365_4_gram44_run0Rows.map Grid.ofRows
private theorem box26365_4_gram44_run0_eq : (box26365_4_gram42_right.bind (run row26365Orientation.signs 6 0x824084308420804384628042)) = box26365_4_gram44_run0 := by decide +kernel

private theorem box26365_4_gram44_run : box26365_4_gram42_right.bind (run row26365Orientation.signs 6 0x824084308420804384628042) = box26365_4_gram44_run0 :=
  box26365_4_gram44_run0_eq

def box26365_4_gram44 : Tree 12 := .close 6 0x824084308420804384628042
private theorem box26365_4_gram44_checked : box26365_4_gram44.checkToFrom row26365Orientation.signs (fun _ => false) box26365_4_gram42_right = true :=
  Tree.checkToFrom_close_eq box26365_4_gram44_run (by decide +kernel)

def box26365_4_gram42 : Tree 12 := .split 0 0x0 2 4 (-88329819053135) box26365_4_gram43 box26365_4_gram44
private theorem box26365_4_gram42_checked : box26365_4_gram42.checkToFrom row26365Orientation.signs (fun _ => false) box26365_4_gram41_left = true :=
  Tree.checkToFrom_split_eq box26365_4_gram42_run box26365_4_gram42_left_eq box26365_4_gram42_right_eq box26365_4_gram43_checked box26365_4_gram44_checked

private theorem box26365_4_gram45_run : box26365_4_gram41_right.bind (run row26365Orientation.signs 0 0x0) = box26365_4_gram41_right :=
  run_from_zero row26365Orientation.signs 0 box26365_4_gram41_right

private def box26365_4_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_4_gram41_right 0 0 2 4 (-88329819053135) false).map Grid.toRows)
private def box26365_4_gram45_left : Option (Grid 12) := box26365_4_gram45_leftRows.map Grid.ofRows
private theorem box26365_4_gram45_left_eq : splitChild? row26365Orientation.signs box26365_4_gram41_right 0 0 2 4 (-88329819053135) false = box26365_4_gram45_left := by decide +kernel

private def box26365_4_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_4_gram41_right 0 0 2 4 (-88329819053135) true).map Grid.toRows)
private def box26365_4_gram45_right : Option (Grid 12) := box26365_4_gram45_rightRows.map Grid.ofRows
private theorem box26365_4_gram45_right_eq : splitChild? row26365Orientation.signs box26365_4_gram41_right 0 0 2 4 (-88329819053135) true = box26365_4_gram45_right := by decide +kernel

private def box26365_4_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_4_gram45_left.bind (run row26365Orientation.signs 32 0x21b8b297b1a5a165b982b53265a152a1a26153415421b980328098408240324021408420b287b1a6a186a1653294549352938143b382b082804265a154918061a821a260216087409340872084206120b287a186a1656194a0648064659390426042846063409140913060749072a842874276427042a264749296423240))).map Grid.toRows)
private def box26365_4_gram46_run0 : Option (Grid 12) := box26365_4_gram46_run0Rows.map Grid.ofRows
private theorem box26365_4_gram46_run0_eq : (box26365_4_gram45_left.bind (run row26365Orientation.signs 32 0x21b8b297b1a5a165b982b53265a152a1a26153415421b980328098408240324021408420b287b1a6a186a1653294549352938143b382b082804265a154918061a821a260216087409340872084206120b287a186a1656194a0648064659390426042846063409140913060749072a842874276427042a264749296423240)) = box26365_4_gram46_run0 := by decide +kernel

private def box26365_4_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_4_gram46_run0.bind (run row26365Orientation.signs 31 0x21b8b297b1a5a165b982b53265a152a1a26153415421b980328098408240324021408420b287b1a6a186a1653294549352938143b382b082804265a15491))).map Grid.toRows)
private def box26365_4_gram46_run32 : Option (Grid 12) := box26365_4_gram46_run32Rows.map Grid.ofRows
private theorem box26365_4_gram46_run32_eq : (box26365_4_gram46_run0.bind (run row26365Orientation.signs 31 0x21b8b297b1a5a165b982b53265a152a1a26153415421b980328098408240324021408420b287b1a6a186a1653294549352938143b382b082804265a15491)) = box26365_4_gram46_run32 := by decide +kernel

private theorem box26365_4_gram46_run : box26365_4_gram45_left.bind (run row26365Orientation.signs 63 0x21b8b297b1a5a165b982b53265a152a1a26153415421b980328098408240324021408420b287b1a6a186a1653294549352938143b382b082804265a154918061a821a260216087409340872084206120b287a186a1656194a0648064659390426042846063409140913060749072a842874276427042a264749296423240) = box26365_4_gram46_run32 :=
  run_from_eq row26365Orientation.signs 32 31 0x21b8b297b1a5a165b982b53265a152a1a26153415421b980328098408240324021408420b287b1a6a186a1653294549352938143b382b082804265a154918061a821a260216087409340872084206120b287a186a1656194a0648064659390426042846063409140913060749072a842874276427042a264749296423240 box26365_4_gram46_run0_eq (box26365_4_gram46_run32_eq)

def box26365_4_gram46 : Tree 12 := .close 63 0x21b8b297b1a5a165b982b53265a152a1a26153415421b980328098408240324021408420b287b1a6a186a1653294549352938143b382b082804265a154918061a821a260216087409340872084206120b287a186a1656194a0648064659390426042846063409140913060749072a842874276427042a264749296423240
private theorem box26365_4_gram46_checked : box26365_4_gram46.checkToFrom row26365Orientation.signs (fun _ => false) box26365_4_gram45_left = true :=
  Tree.checkToFrom_close_eq box26365_4_gram46_run (by decide +kernel)

private def box26365_4_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_4_gram45_right.bind (run row26365Orientation.signs 6 0x824084308420804384628042))).map Grid.toRows)
private def box26365_4_gram47_run0 : Option (Grid 12) := box26365_4_gram47_run0Rows.map Grid.ofRows
private theorem box26365_4_gram47_run0_eq : (box26365_4_gram45_right.bind (run row26365Orientation.signs 6 0x824084308420804384628042)) = box26365_4_gram47_run0 := by decide +kernel

private theorem box26365_4_gram47_run : box26365_4_gram45_right.bind (run row26365Orientation.signs 6 0x824084308420804384628042) = box26365_4_gram47_run0 :=
  box26365_4_gram47_run0_eq

def box26365_4_gram47 : Tree 12 := .close 6 0x824084308420804384628042
private theorem box26365_4_gram47_checked : box26365_4_gram47.checkToFrom row26365Orientation.signs (fun _ => false) box26365_4_gram45_right = true :=
  Tree.checkToFrom_close_eq box26365_4_gram47_run (by decide +kernel)

def box26365_4_gram45 : Tree 12 := .split 0 0x0 2 4 (-88329819053135) box26365_4_gram46 box26365_4_gram47
private theorem box26365_4_gram45_checked : box26365_4_gram45.checkToFrom row26365Orientation.signs (fun _ => false) box26365_4_gram41_right = true :=
  Tree.checkToFrom_split_eq box26365_4_gram45_run box26365_4_gram45_left_eq box26365_4_gram45_right_eq box26365_4_gram46_checked box26365_4_gram47_checked

def box26365_4_gram41 : Tree 12 := .split 1 0x8462 2 9 (-182168797330019) box26365_4_gram42 box26365_4_gram45
private theorem box26365_4_gram41_checked : box26365_4_gram41.checkToFrom row26365Orientation.signs (fun _ => false) box26365_4_gram40_left = true :=
  Tree.checkToFrom_split_eq box26365_4_gram41_run box26365_4_gram41_left_eq box26365_4_gram41_right_eq box26365_4_gram42_checked box26365_4_gram45_checked

private def box26365_4_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_4_gram40_right.bind (run row26365Orientation.signs 5 0x84308420804384628042))).map Grid.toRows)
private def box26365_4_gram48_run0 : Option (Grid 12) := box26365_4_gram48_run0Rows.map Grid.ofRows
private theorem box26365_4_gram48_run0_eq : (box26365_4_gram40_right.bind (run row26365Orientation.signs 5 0x84308420804384628042)) = box26365_4_gram48_run0 := by decide +kernel

private theorem box26365_4_gram48_run : box26365_4_gram40_right.bind (run row26365Orientation.signs 5 0x84308420804384628042) = box26365_4_gram48_run0 :=
  box26365_4_gram48_run0_eq

def box26365_4_gram48 : Tree 12 := .close 5 0x84308420804384628042
private theorem box26365_4_gram48_checked : box26365_4_gram48.checkToFrom row26365Orientation.signs (fun _ => false) box26365_4_gram40_right = true :=
  Tree.checkToFrom_close_eq box26365_4_gram48_run (by decide +kernel)

def box26365_4_gram40 : Tree 12 := .split 0 0x0 2 4 (-66385871282248) box26365_4_gram41 box26365_4_gram48
private theorem box26365_4_gram40_checked : box26365_4_gram40.checkToFrom row26365Orientation.signs (fun _ => false) box26365_4_gram39_left = true :=
  Tree.checkToFrom_split_eq box26365_4_gram40_run box26365_4_gram40_left_eq box26365_4_gram40_right_eq box26365_4_gram41_checked box26365_4_gram48_checked

private theorem box26365_4_gram49_run : box26365_4_gram39_right.bind (run row26365Orientation.signs 0 0x0) = box26365_4_gram39_right :=
  run_from_zero row26365Orientation.signs 0 box26365_4_gram39_right

private def box26365_4_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_4_gram39_right 0 0 2 4 (-66385871282248) false).map Grid.toRows)
private def box26365_4_gram49_left : Option (Grid 12) := box26365_4_gram49_leftRows.map Grid.ofRows
private theorem box26365_4_gram49_left_eq : splitChild? row26365Orientation.signs box26365_4_gram39_right 0 0 2 4 (-66385871282248) false = box26365_4_gram49_left := by decide +kernel

private def box26365_4_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_4_gram39_right 0 0 2 4 (-66385871282248) true).map Grid.toRows)
private def box26365_4_gram49_right : Option (Grid 12) := box26365_4_gram49_rightRows.map Grid.ofRows
private theorem box26365_4_gram49_right_eq : splitChild? row26365Orientation.signs box26365_4_gram39_right 0 0 2 4 (-66385871282248) true = box26365_4_gram49_right := by decide +kernel

private theorem box26365_4_gram50_run : box26365_4_gram49_left.bind (run row26365Orientation.signs 0 0x0) = box26365_4_gram49_left :=
  run_from_zero row26365Orientation.signs 0 box26365_4_gram49_left

private def box26365_4_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_4_gram49_left 0 0 2 9 (-135236266643703) false).map Grid.toRows)
private def box26365_4_gram50_left : Option (Grid 12) := box26365_4_gram50_leftRows.map Grid.ofRows
private theorem box26365_4_gram50_left_eq : splitChild? row26365Orientation.signs box26365_4_gram49_left 0 0 2 9 (-135236266643703) false = box26365_4_gram50_left := by decide +kernel

private def box26365_4_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_4_gram49_left 0 0 2 9 (-135236266643703) true).map Grid.toRows)
private def box26365_4_gram50_right : Option (Grid 12) := box26365_4_gram50_rightRows.map Grid.ofRows
private theorem box26365_4_gram50_right_eq : splitChild? row26365Orientation.signs box26365_4_gram49_left 0 0 2 9 (-135236266643703) true = box26365_4_gram50_right := by decide +kernel

private def box26365_4_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_4_gram50_left.bind (run row26365Orientation.signs 1 0x7492))).map Grid.toRows)
private def box26365_4_gram51_run0 : Option (Grid 12) := box26365_4_gram51_run0Rows.map Grid.ofRows
private theorem box26365_4_gram51_run0_eq : (box26365_4_gram50_left.bind (run row26365Orientation.signs 1 0x7492)) = box26365_4_gram51_run0 := by decide +kernel

private theorem box26365_4_gram51_run : box26365_4_gram50_left.bind (run row26365Orientation.signs 1 0x7492) = box26365_4_gram51_run0 :=
  box26365_4_gram51_run0_eq

private def box26365_4_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_4_gram51_run0 0 0 2 4 (-88329819053135) false).map Grid.toRows)
private def box26365_4_gram51_left : Option (Grid 12) := box26365_4_gram51_leftRows.map Grid.ofRows
private theorem box26365_4_gram51_left_eq : splitChild? row26365Orientation.signs box26365_4_gram51_run0 0 0 2 4 (-88329819053135) false = box26365_4_gram51_left := by decide +kernel

private def box26365_4_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_4_gram51_run0 0 0 2 4 (-88329819053135) true).map Grid.toRows)
private def box26365_4_gram51_right : Option (Grid 12) := box26365_4_gram51_rightRows.map Grid.ofRows
private theorem box26365_4_gram51_right_eq : splitChild? row26365Orientation.signs box26365_4_gram51_run0 0 0 2 4 (-88329819053135) true = box26365_4_gram51_right := by decide +kernel

private def box26365_4_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_4_gram51_left.bind (run row26365Orientation.signs 11 0x70647692749270926092964290429240907270427492))).map Grid.toRows)
private def box26365_4_gram52_run0 : Option (Grid 12) := box26365_4_gram52_run0Rows.map Grid.ofRows
private theorem box26365_4_gram52_run0_eq : (box26365_4_gram51_left.bind (run row26365Orientation.signs 11 0x70647692749270926092964290429240907270427492)) = box26365_4_gram52_run0 := by decide +kernel

private theorem box26365_4_gram52_run : box26365_4_gram51_left.bind (run row26365Orientation.signs 11 0x70647692749270926092964290429240907270427492) = box26365_4_gram52_run0 :=
  box26365_4_gram52_run0_eq

def box26365_4_gram52 : Tree 12 := .close 11 0x70647692749270926092964290429240907270427492
private theorem box26365_4_gram52_checked : box26365_4_gram52.checkToFrom row26365Orientation.signs (fun _ => false) box26365_4_gram51_left = true :=
  Tree.checkToFrom_close_eq box26365_4_gram52_run (by decide +kernel)

private def box26365_4_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_4_gram51_right.bind (run row26365Orientation.signs 9 0x209790647064749260929072964276427042))).map Grid.toRows)
private def box26365_4_gram53_run0 : Option (Grid 12) := box26365_4_gram53_run0Rows.map Grid.ofRows
private theorem box26365_4_gram53_run0_eq : (box26365_4_gram51_right.bind (run row26365Orientation.signs 9 0x209790647064749260929072964276427042)) = box26365_4_gram53_run0 := by decide +kernel

private theorem box26365_4_gram53_run : box26365_4_gram51_right.bind (run row26365Orientation.signs 9 0x209790647064749260929072964276427042) = box26365_4_gram53_run0 :=
  box26365_4_gram53_run0_eq

def box26365_4_gram53 : Tree 12 := .close 9 0x209790647064749260929072964276427042
private theorem box26365_4_gram53_checked : box26365_4_gram53.checkToFrom row26365Orientation.signs (fun _ => false) box26365_4_gram51_right = true :=
  Tree.checkToFrom_close_eq box26365_4_gram53_run (by decide +kernel)

def box26365_4_gram51 : Tree 12 := .split 1 0x7492 2 4 (-88329819053135) box26365_4_gram52 box26365_4_gram53
private theorem box26365_4_gram51_checked : box26365_4_gram51.checkToFrom row26365Orientation.signs (fun _ => false) box26365_4_gram50_left = true :=
  Tree.checkToFrom_split_eq box26365_4_gram51_run box26365_4_gram51_left_eq box26365_4_gram51_right_eq box26365_4_gram52_checked box26365_4_gram53_checked

private def box26365_4_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_4_gram50_right.bind (run row26365Orientation.signs 7 0x9072706476927492609296429042))).map Grid.toRows)
private def box26365_4_gram54_run0 : Option (Grid 12) := box26365_4_gram54_run0Rows.map Grid.ofRows
private theorem box26365_4_gram54_run0_eq : (box26365_4_gram50_right.bind (run row26365Orientation.signs 7 0x9072706476927492609296429042)) = box26365_4_gram54_run0 := by decide +kernel

private theorem box26365_4_gram54_run : box26365_4_gram50_right.bind (run row26365Orientation.signs 7 0x9072706476927492609296429042) = box26365_4_gram54_run0 :=
  box26365_4_gram54_run0_eq

private def box26365_4_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_4_gram54_run0 0 0 2 4 (-88329819053135) false).map Grid.toRows)
private def box26365_4_gram54_left : Option (Grid 12) := box26365_4_gram54_leftRows.map Grid.ofRows
private theorem box26365_4_gram54_left_eq : splitChild? row26365Orientation.signs box26365_4_gram54_run0 0 0 2 4 (-88329819053135) false = box26365_4_gram54_left := by decide +kernel

private def box26365_4_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_4_gram54_run0 0 0 2 4 (-88329819053135) true).map Grid.toRows)
private def box26365_4_gram54_right : Option (Grid 12) := box26365_4_gram54_rightRows.map Grid.ofRows
private theorem box26365_4_gram54_right_eq : splitChild? row26365Orientation.signs box26365_4_gram54_run0 0 0 2 4 (-88329819053135) true = box26365_4_gram54_right := by decide +kernel

private def box26365_4_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_4_gram54_left.bind (run row26365Orientation.signs 4 0x9072706290426042))).map Grid.toRows)
private def box26365_4_gram55_run0 : Option (Grid 12) := box26365_4_gram55_run0Rows.map Grid.ofRows
private theorem box26365_4_gram55_run0_eq : (box26365_4_gram54_left.bind (run row26365Orientation.signs 4 0x9072706290426042)) = box26365_4_gram55_run0 := by decide +kernel

private theorem box26365_4_gram55_run : box26365_4_gram54_left.bind (run row26365Orientation.signs 4 0x9072706290426042) = box26365_4_gram55_run0 :=
  box26365_4_gram55_run0_eq

def box26365_4_gram55 : Tree 12 := .close 4 0x9072706290426042
private theorem box26365_4_gram55_checked : box26365_4_gram55.checkToFrom row26365Orientation.signs (fun _ => false) box26365_4_gram54_left = true :=
  Tree.checkToFrom_close_eq box26365_4_gram55_run (by decide +kernel)

private def box26365_4_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_4_gram54_right.bind (run row26365Orientation.signs 2 0x90429240))).map Grid.toRows)
private def box26365_4_gram56_run0 : Option (Grid 12) := box26365_4_gram56_run0Rows.map Grid.ofRows
private theorem box26365_4_gram56_run0_eq : (box26365_4_gram54_right.bind (run row26365Orientation.signs 2 0x90429240)) = box26365_4_gram56_run0 := by decide +kernel

private theorem box26365_4_gram56_run : box26365_4_gram54_right.bind (run row26365Orientation.signs 2 0x90429240) = box26365_4_gram56_run0 :=
  box26365_4_gram56_run0_eq

def box26365_4_gram56 : Tree 12 := .close 2 0x90429240
private theorem box26365_4_gram56_checked : box26365_4_gram56.checkToFrom row26365Orientation.signs (fun _ => false) box26365_4_gram54_right = true :=
  Tree.checkToFrom_close_eq box26365_4_gram56_run (by decide +kernel)

def box26365_4_gram54 : Tree 12 := .split 7 0x9072706476927492609296429042 2 4 (-88329819053135) box26365_4_gram55 box26365_4_gram56
private theorem box26365_4_gram54_checked : box26365_4_gram54.checkToFrom row26365Orientation.signs (fun _ => false) box26365_4_gram50_right = true :=
  Tree.checkToFrom_split_eq box26365_4_gram54_run box26365_4_gram54_left_eq box26365_4_gram54_right_eq box26365_4_gram55_checked box26365_4_gram56_checked

def box26365_4_gram50 : Tree 12 := .split 0 0x0 2 9 (-135236266643703) box26365_4_gram51 box26365_4_gram54
private theorem box26365_4_gram50_checked : box26365_4_gram50.checkToFrom row26365Orientation.signs (fun _ => false) box26365_4_gram49_left = true :=
  Tree.checkToFrom_split_eq box26365_4_gram50_run box26365_4_gram50_left_eq box26365_4_gram50_right_eq box26365_4_gram51_checked box26365_4_gram54_checked

private def box26365_4_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_4_gram49_right.bind (run row26365Orientation.signs 5 0x84308420804384628042))).map Grid.toRows)
private def box26365_4_gram57_run0 : Option (Grid 12) := box26365_4_gram57_run0Rows.map Grid.ofRows
private theorem box26365_4_gram57_run0_eq : (box26365_4_gram49_right.bind (run row26365Orientation.signs 5 0x84308420804384628042)) = box26365_4_gram57_run0 := by decide +kernel

private theorem box26365_4_gram57_run : box26365_4_gram49_right.bind (run row26365Orientation.signs 5 0x84308420804384628042) = box26365_4_gram57_run0 :=
  box26365_4_gram57_run0_eq

def box26365_4_gram57 : Tree 12 := .close 5 0x84308420804384628042
private theorem box26365_4_gram57_checked : box26365_4_gram57.checkToFrom row26365Orientation.signs (fun _ => false) box26365_4_gram49_right = true :=
  Tree.checkToFrom_close_eq box26365_4_gram57_run (by decide +kernel)

def box26365_4_gram49 : Tree 12 := .split 0 0x0 2 4 (-66385871282248) box26365_4_gram50 box26365_4_gram57
private theorem box26365_4_gram49_checked : box26365_4_gram49.checkToFrom row26365Orientation.signs (fun _ => false) box26365_4_gram39_right = true :=
  Tree.checkToFrom_split_eq box26365_4_gram49_run box26365_4_gram49_left_eq box26365_4_gram49_right_eq box26365_4_gram50_checked box26365_4_gram57_checked

def box26365_4_gram39 : Tree 12 := .split 0 0x0 2 9 (-158702531986861) box26365_4_gram40 box26365_4_gram49
theorem box26365_4_gram39_checked : box26365_4_gram39.checkToFrom row26365Orientation.signs (fun _ => false) box26365_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box26365_4_gram39_run box26365_4_gram39_left_eq box26365_4_gram39_right_eq box26365_4_gram40_checked box26365_4_gram49_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
