module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box01.Bounds

/-! # Gram checks for row 23830 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23830_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_1_gram0_left.bind (run row23830Orientation.signs 27 0x738575324251502121303210738521537532321073857532213032107385215375322130321073852153753221303210215321303210))).map Grid.toRows)
private def box23830_1_gram1_run0 : Option (Grid 12) := box23830_1_gram1_run0Rows.map Grid.ofRows
private theorem box23830_1_gram1_run0_eq : (box23830_1_gram0_left.bind (run row23830Orientation.signs 27 0x738575324251502121303210738521537532321073857532213032107385215375322130321073852153753221303210215321303210)) = box23830_1_gram1_run0 := by decide +kernel

private theorem box23830_1_gram1_run : box23830_1_gram0_left.bind (run row23830Orientation.signs 27 0x738575324251502121303210738521537532321073857532213032107385215375322130321073852153753221303210215321303210) = box23830_1_gram1_run0 :=
  box23830_1_gram1_run0_eq

private def box23830_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_1_gram1_run0 0 0 1 11 (62142239410324) false).map Grid.toRows)
private def box23830_1_gram1_left : Option (Grid 12) := box23830_1_gram1_leftRows.map Grid.ofRows
private theorem box23830_1_gram1_left_eq : splitChild? row23830Orientation.signs box23830_1_gram1_run0 0 0 1 11 (62142239410324) false = box23830_1_gram1_left := by decide +kernel

private def box23830_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_1_gram1_run0 0 0 1 11 (62142239410324) true).map Grid.toRows)
private def box23830_1_gram1_right : Option (Grid 12) := box23830_1_gram1_rightRows.map Grid.ofRows
private theorem box23830_1_gram1_right_eq : splitChild? row23830Orientation.signs box23830_1_gram1_run0 0 0 1 11 (62142239410324) true = box23830_1_gram1_right := by decide +kernel

private def box23830_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_1_gram1_left.bind (run row23830Orientation.signs 32 0x82767685867576a4825365727532743286b165b1432161b0b69064903240213064a774a661b57685738576a4b15442532153904386727532743286b165b154b1b05140514321502161b0b6903240213064a761b57685738576a4b154825342532153867276427532743286b165b154b1b05140514321502161b0b69064903240213061b5738576a4b15482534253215386427532743284b154b1b051405143215021b690324021307385b154825342532153753254b1b05143215021324021307385b15442532153753254b143213240b154425354b184514321b154425354b1b041))).map Grid.toRows)
private def box23830_1_gram2_run0 : Option (Grid 12) := box23830_1_gram2_run0Rows.map Grid.ofRows
private theorem box23830_1_gram2_run0_eq : (box23830_1_gram1_left.bind (run row23830Orientation.signs 32 0x82767685867576a4825365727532743286b165b1432161b0b69064903240213064a774a661b57685738576a4b15442532153904386727532743286b165b154b1b05140514321502161b0b6903240213064a761b57685738576a4b154825342532153867276427532743286b165b154b1b05140514321502161b0b69064903240213061b5738576a4b15482534253215386427532743284b154b1b051405143215021b690324021307385b154825342532153753254b1b05143215021324021307385b15442532153753254b143213240b154425354b184514321b154425354b1b041)) = box23830_1_gram2_run0 := by decide +kernel

private def box23830_1_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_1_gram2_run0.bind (run row23830Orientation.signs 32 0x82767685867576a4825365727532743286b165b1432161b0b69064903240213064a774a661b57685738576a4b15442532153904386727532743286b165b154b1b05140514321502161b0b6903240213064a761b57685738576a4b154825342532153867276427532743286b165b154b1b05140514321502161b0b69064903240213061b5738576a4b15482534253215386427532743284b154b1b051405143215021))).map Grid.toRows)
private def box23830_1_gram2_run32 : Option (Grid 12) := box23830_1_gram2_run32Rows.map Grid.ofRows
private theorem box23830_1_gram2_run32_eq : (box23830_1_gram2_run0.bind (run row23830Orientation.signs 32 0x82767685867576a4825365727532743286b165b1432161b0b69064903240213064a774a661b57685738576a4b15442532153904386727532743286b165b154b1b05140514321502161b0b6903240213064a761b57685738576a4b154825342532153867276427532743286b165b154b1b05140514321502161b0b69064903240213061b5738576a4b15482534253215386427532743284b154b1b051405143215021)) = box23830_1_gram2_run32 := by decide +kernel

private def box23830_1_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_1_gram2_run32.bind (run row23830Orientation.signs 32 0x82767685867576a4825365727532743286b165b1432161b0b69064903240213064a774a661b57685738576a4b15442532153904386727532743286b165b154b1b05140514321502161b0b6903240213064a761b57685738576a4b154825342532153))).map Grid.toRows)
private def box23830_1_gram2_run64 : Option (Grid 12) := box23830_1_gram2_run64Rows.map Grid.ofRows
private theorem box23830_1_gram2_run64_eq : (box23830_1_gram2_run32.bind (run row23830Orientation.signs 32 0x82767685867576a4825365727532743286b165b1432161b0b69064903240213064a774a661b57685738576a4b15442532153904386727532743286b165b154b1b05140514321502161b0b6903240213064a761b57685738576a4b154825342532153)) = box23830_1_gram2_run64 := by decide +kernel

private def box23830_1_gram2_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_1_gram2_run64.bind (run row23830Orientation.signs 17 0x82767685867576a4825365727532743286b165b1432161b0b69064903240213064a7))).map Grid.toRows)
private def box23830_1_gram2_run96 : Option (Grid 12) := box23830_1_gram2_run96Rows.map Grid.ofRows
private theorem box23830_1_gram2_run96_eq : (box23830_1_gram2_run64.bind (run row23830Orientation.signs 17 0x82767685867576a4825365727532743286b165b1432161b0b69064903240213064a7)) = box23830_1_gram2_run96 := by decide +kernel

private theorem box23830_1_gram2_run : box23830_1_gram1_left.bind (run row23830Orientation.signs 113 0x82767685867576a4825365727532743286b165b1432161b0b69064903240213064a774a661b57685738576a4b15442532153904386727532743286b165b154b1b05140514321502161b0b6903240213064a761b57685738576a4b154825342532153867276427532743286b165b154b1b05140514321502161b0b69064903240213061b5738576a4b15482534253215386427532743284b154b1b051405143215021b690324021307385b154825342532153753254b1b05143215021324021307385b15442532153753254b143213240b154425354b184514321b154425354b1b041) = box23830_1_gram2_run96 :=
  run_from_eq row23830Orientation.signs 32 81 0x82767685867576a4825365727532743286b165b1432161b0b69064903240213064a774a661b57685738576a4b15442532153904386727532743286b165b154b1b05140514321502161b0b6903240213064a761b57685738576a4b154825342532153867276427532743286b165b154b1b05140514321502161b0b69064903240213061b5738576a4b15482534253215386427532743284b154b1b051405143215021b690324021307385b154825342532153753254b1b05143215021324021307385b15442532153753254b143213240b154425354b184514321b154425354b1b041 box23830_1_gram2_run0_eq (run_from_eq row23830Orientation.signs 32 49 0x82767685867576a4825365727532743286b165b1432161b0b69064903240213064a774a661b57685738576a4b15442532153904386727532743286b165b154b1b05140514321502161b0b6903240213064a761b57685738576a4b154825342532153867276427532743286b165b154b1b05140514321502161b0b69064903240213061b5738576a4b15482534253215386427532743284b154b1b051405143215021 box23830_1_gram2_run32_eq (run_from_eq row23830Orientation.signs 32 17 0x82767685867576a4825365727532743286b165b1432161b0b69064903240213064a774a661b57685738576a4b15442532153904386727532743286b165b154b1b05140514321502161b0b6903240213064a761b57685738576a4b154825342532153 box23830_1_gram2_run64_eq (box23830_1_gram2_run96_eq)))

def box23830_1_gram2 : Tree 12 := .close 113 0x82767685867576a4825365727532743286b165b1432161b0b69064903240213064a774a661b57685738576a4b15442532153904386727532743286b165b154b1b05140514321502161b0b6903240213064a761b57685738576a4b154825342532153867276427532743286b165b154b1b05140514321502161b0b69064903240213061b5738576a4b15482534253215386427532743284b154b1b051405143215021b690324021307385b154825342532153753254b1b05143215021324021307385b15442532153753254b143213240b154425354b184514321b154425354b1b041
private theorem box23830_1_gram2_checked : box23830_1_gram2.checkToFrom row23830Orientation.signs (fun _ => false) box23830_1_gram1_left = true :=
  Tree.checkToFrom_close_eq box23830_1_gram2_run (by decide +kernel)

private def box23830_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_1_gram1_right.bind (run row23830Orientation.signs 1 0x54b1))).map Grid.toRows)
private def box23830_1_gram3_run0 : Option (Grid 12) := box23830_1_gram3_run0Rows.map Grid.ofRows
private theorem box23830_1_gram3_run0_eq : (box23830_1_gram1_right.bind (run row23830Orientation.signs 1 0x54b1)) = box23830_1_gram3_run0 := by decide +kernel

private theorem box23830_1_gram3_run : box23830_1_gram1_right.bind (run row23830Orientation.signs 1 0x54b1) = box23830_1_gram3_run0 :=
  box23830_1_gram3_run0_eq

private def box23830_1_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_1_gram3_run0 0 0 0 5 (161330786046403) false).map Grid.toRows)
private def box23830_1_gram3_left : Option (Grid 12) := box23830_1_gram3_leftRows.map Grid.ofRows
private theorem box23830_1_gram3_left_eq : splitChild? row23830Orientation.signs box23830_1_gram3_run0 0 0 0 5 (161330786046403) false = box23830_1_gram3_left := by decide +kernel

private def box23830_1_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_1_gram3_run0 0 0 0 5 (161330786046403) true).map Grid.toRows)
private def box23830_1_gram3_right : Option (Grid 12) := box23830_1_gram3_rightRows.map Grid.ofRows
private theorem box23830_1_gram3_right_eq : splitChild? row23830Orientation.signs box23830_1_gram3_run0 0 0 0 5 (161330786046403) true = box23830_1_gram3_right := by decide +kernel

private def box23830_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_1_gram3_left.bind (run row23830Orientation.signs 32 0x907697b576a495737053607297627532703276b1b781532053109210321061b764a774a6738576a4978398537153705361727532713276b1b781b75174515021b6906150215095409240853021305320531042103210738576a4715361b26572753271327451b251b0515021b690215085302130532053103210738576a4715375327132b051853150216490215091402130742053104210321073854253705375324051502143902150213053203210738580514051502121505310))).map Grid.toRows)
private def box23830_1_gram4_run0 : Option (Grid 12) := box23830_1_gram4_run0Rows.map Grid.ofRows
private theorem box23830_1_gram4_run0_eq : (box23830_1_gram3_left.bind (run row23830Orientation.signs 32 0x907697b576a495737053607297627532703276b1b781532053109210321061b764a774a6738576a4978398537153705361727532713276b1b781b75174515021b6906150215095409240853021305320531042103210738576a4715361b26572753271327451b251b0515021b690215085302130532053103210738576a4715375327132b051853150216490215091402130742053104210321073854253705375324051502143902150213053203210738580514051502121505310)) = box23830_1_gram4_run0 := by decide +kernel

private def box23830_1_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_1_gram4_run0.bind (run row23830Orientation.signs 32 0x907697b576a495737053607297627532703276b1b781532053109210321061b764a774a6738576a4978398537153705361727532713276b1b781b75174515021b6906150215095409240853021305320531042103210738576a4715361b26572753271327451b251b0515021b6902150853021305320531032107385))).map Grid.toRows)
private def box23830_1_gram4_run32 : Option (Grid 12) := box23830_1_gram4_run32Rows.map Grid.ofRows
private theorem box23830_1_gram4_run32_eq : (box23830_1_gram4_run0.bind (run row23830Orientation.signs 32 0x907697b576a495737053607297627532703276b1b781532053109210321061b764a774a6738576a4978398537153705361727532713276b1b781b75174515021b6906150215095409240853021305320531042103210738576a4715361b26572753271327451b251b0515021b6902150853021305320531032107385)) = box23830_1_gram4_run32 := by decide +kernel

private def box23830_1_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_1_gram4_run32.bind (run row23830Orientation.signs 30 0x907697b576a495737053607297627532703276b1b781532053109210321061b764a774a6738576a4978398537153705361727532713276b1b781b751))).map Grid.toRows)
private def box23830_1_gram4_run64 : Option (Grid 12) := box23830_1_gram4_run64Rows.map Grid.ofRows
private theorem box23830_1_gram4_run64_eq : (box23830_1_gram4_run32.bind (run row23830Orientation.signs 30 0x907697b576a495737053607297627532703276b1b781532053109210321061b764a774a6738576a4978398537153705361727532713276b1b781b751)) = box23830_1_gram4_run64 := by decide +kernel

private theorem box23830_1_gram4_run : box23830_1_gram3_left.bind (run row23830Orientation.signs 94 0x907697b576a495737053607297627532703276b1b781532053109210321061b764a774a6738576a4978398537153705361727532713276b1b781b75174515021b6906150215095409240853021305320531042103210738576a4715361b26572753271327451b251b0515021b690215085302130532053103210738576a4715375327132b051853150216490215091402130742053104210321073854253705375324051502143902150213053203210738580514051502121505310) = box23830_1_gram4_run64 :=
  run_from_eq row23830Orientation.signs 32 62 0x907697b576a495737053607297627532703276b1b781532053109210321061b764a774a6738576a4978398537153705361727532713276b1b781b75174515021b6906150215095409240853021305320531042103210738576a4715361b26572753271327451b251b0515021b690215085302130532053103210738576a4715375327132b051853150216490215091402130742053104210321073854253705375324051502143902150213053203210738580514051502121505310 box23830_1_gram4_run0_eq (run_from_eq row23830Orientation.signs 32 30 0x907697b576a495737053607297627532703276b1b781532053109210321061b764a774a6738576a4978398537153705361727532713276b1b781b75174515021b6906150215095409240853021305320531042103210738576a4715361b26572753271327451b251b0515021b6902150853021305320531032107385 box23830_1_gram4_run32_eq (box23830_1_gram4_run64_eq))

def box23830_1_gram4 : Tree 12 := .close 94 0x907697b576a495737053607297627532703276b1b781532053109210321061b764a774a6738576a4978398537153705361727532713276b1b781b75174515021b6906150215095409240853021305320531042103210738576a4715361b26572753271327451b251b0515021b690215085302130532053103210738576a4715375327132b051853150216490215091402130742053104210321073854253705375324051502143902150213053203210738580514051502121505310
private theorem box23830_1_gram4_checked : box23830_1_gram4.checkToFrom row23830Orientation.signs (fun _ => false) box23830_1_gram3_left = true :=
  Tree.checkToFrom_close_eq box23830_1_gram4_run (by decide +kernel)

private theorem box23830_1_gram5_run : box23830_1_gram3_right.bind (run row23830Orientation.signs 0 0x0) = box23830_1_gram3_right :=
  run_from_zero row23830Orientation.signs 0 box23830_1_gram3_right

private def box23830_1_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_1_gram3_right 0 0 1 11 (85872992000666) false).map Grid.toRows)
private def box23830_1_gram5_left : Option (Grid 12) := box23830_1_gram5_leftRows.map Grid.ofRows
private theorem box23830_1_gram5_left_eq : splitChild? row23830Orientation.signs box23830_1_gram3_right 0 0 1 11 (85872992000666) false = box23830_1_gram5_left := by decide +kernel

private def box23830_1_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_1_gram3_right 0 0 1 11 (85872992000666) true).map Grid.toRows)
private def box23830_1_gram5_right : Option (Grid 12) := box23830_1_gram5_rightRows.map Grid.ofRows
private theorem box23830_1_gram5_right_eq : splitChild? row23830Orientation.signs box23830_1_gram3_right 0 0 1 11 (85872992000666) true = box23830_1_gram5_right := by decide +kernel

private def box23830_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_1_gram5_left.bind (run row23830Orientation.signs 1 0x54b1))).map Grid.toRows)
private def box23830_1_gram6_run0 : Option (Grid 12) := box23830_1_gram6_run0Rows.map Grid.ofRows
private theorem box23830_1_gram6_run0_eq : (box23830_1_gram5_left.bind (run row23830Orientation.signs 1 0x54b1)) = box23830_1_gram6_run0 := by decide +kernel

private theorem box23830_1_gram6_run : box23830_1_gram5_left.bind (run row23830Orientation.signs 1 0x54b1) = box23830_1_gram6_run0 :=
  box23830_1_gram6_run0_eq

private def box23830_1_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_1_gram6_run0 0 0 0 5 (182928770499391) false).map Grid.toRows)
private def box23830_1_gram6_left : Option (Grid 12) := box23830_1_gram6_leftRows.map Grid.ofRows
private theorem box23830_1_gram6_left_eq : splitChild? row23830Orientation.signs box23830_1_gram6_run0 0 0 0 5 (182928770499391) false = box23830_1_gram6_left := by decide +kernel

private def box23830_1_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_1_gram6_run0 0 0 0 5 (182928770499391) true).map Grid.toRows)
private def box23830_1_gram6_right : Option (Grid 12) := box23830_1_gram6_rightRows.map Grid.ofRows
private theorem box23830_1_gram6_right_eq : splitChild? row23830Orientation.signs box23830_1_gram6_run0 0 0 0 5 (182928770499391) true = box23830_1_gram6_right := by decide +kernel

private def box23830_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_1_gram6_left.bind (run row23830Orientation.signs 32 0x608780b670b6b786b0867685867576a47453703286b164a774a661b5738576a47453867265727532654176b0738576a474538253705375327032b781321061b57385715321536572b76276527532b251654164902130321086b97385718576a47453753294b064b061b0b69021303210738575324351b051405121505310))).map Grid.toRows)
private def box23830_1_gram7_run0 : Option (Grid 12) := box23830_1_gram7_run0Rows.map Grid.ofRows
private theorem box23830_1_gram7_run0_eq : (box23830_1_gram6_left.bind (run row23830Orientation.signs 32 0x608780b670b6b786b0867685867576a47453703286b164a774a661b5738576a47453867265727532654176b0738576a474538253705375327032b781321061b57385715321536572b76276527532b251654164902130321086b97385718576a47453753294b064b061b0b69021303210738575324351b051405121505310)) = box23830_1_gram7_run0 := by decide +kernel

private def box23830_1_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_1_gram7_run0.bind (run row23830Orientation.signs 31 0x608780b670b6b786b0867685867576a47453703286b164a774a661b5738576a47453867265727532654176b0738576a474538253705375327032b7813210))).map Grid.toRows)
private def box23830_1_gram7_run32 : Option (Grid 12) := box23830_1_gram7_run32Rows.map Grid.ofRows
private theorem box23830_1_gram7_run32_eq : (box23830_1_gram7_run0.bind (run row23830Orientation.signs 31 0x608780b670b6b786b0867685867576a47453703286b164a774a661b5738576a47453867265727532654176b0738576a474538253705375327032b7813210)) = box23830_1_gram7_run32 := by decide +kernel

private theorem box23830_1_gram7_run : box23830_1_gram6_left.bind (run row23830Orientation.signs 63 0x608780b670b6b786b0867685867576a47453703286b164a774a661b5738576a47453867265727532654176b0738576a474538253705375327032b781321061b57385715321536572b76276527532b251654164902130321086b97385718576a47453753294b064b061b0b69021303210738575324351b051405121505310) = box23830_1_gram7_run32 :=
  run_from_eq row23830Orientation.signs 32 31 0x608780b670b6b786b0867685867576a47453703286b164a774a661b5738576a47453867265727532654176b0738576a474538253705375327032b781321061b57385715321536572b76276527532b251654164902130321086b97385718576a47453753294b064b061b0b69021303210738575324351b051405121505310 box23830_1_gram7_run0_eq (box23830_1_gram7_run32_eq)

def box23830_1_gram7 : Tree 12 := .close 63 0x608780b670b6b786b0867685867576a47453703286b164a774a661b5738576a47453867265727532654176b0738576a474538253705375327032b781321061b57385715321536572b76276527532b251654164902130321086b97385718576a47453753294b064b061b0b69021303210738575324351b051405121505310
private theorem box23830_1_gram7_checked : box23830_1_gram7.checkToFrom row23830Orientation.signs (fun _ => false) box23830_1_gram6_left = true :=
  Tree.checkToFrom_close_eq box23830_1_gram7_run (by decide +kernel)

private def box23830_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_1_gram6_right.bind (run row23830Orientation.signs 20 0x6490321086b973859043753294b0b690738521539043753294b0321021534351b051405121505310))).map Grid.toRows)
private def box23830_1_gram8_run0 : Option (Grid 12) := box23830_1_gram8_run0Rows.map Grid.ofRows
private theorem box23830_1_gram8_run0_eq : (box23830_1_gram6_right.bind (run row23830Orientation.signs 20 0x6490321086b973859043753294b0b690738521539043753294b0321021534351b051405121505310)) = box23830_1_gram8_run0 := by decide +kernel

private theorem box23830_1_gram8_run : box23830_1_gram6_right.bind (run row23830Orientation.signs 20 0x6490321086b973859043753294b0b690738521539043753294b0321021534351b051405121505310) = box23830_1_gram8_run0 :=
  box23830_1_gram8_run0_eq

private def box23830_1_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_1_gram8_run0 0 0 1 11 (74007615705495) false).map Grid.toRows)
private def box23830_1_gram8_left : Option (Grid 12) := box23830_1_gram8_leftRows.map Grid.ofRows
private theorem box23830_1_gram8_left_eq : splitChild? row23830Orientation.signs box23830_1_gram8_run0 0 0 1 11 (74007615705495) false = box23830_1_gram8_left := by decide +kernel

private def box23830_1_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_1_gram8_run0 0 0 1 11 (74007615705495) true).map Grid.toRows)
private def box23830_1_gram8_right : Option (Grid 12) := box23830_1_gram8_rightRows.map Grid.ofRows
private theorem box23830_1_gram8_right_eq : splitChild? row23830Orientation.signs box23830_1_gram8_run0 0 0 1 11 (74007615705495) true = box23830_1_gram8_right := by decide +kernel

private def box23830_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_1_gram8_left.bind (run row23830Orientation.signs 28 0x867576a476527532743286b165b164b061b0b690324064a774a676a4425390437652753265b14351405194b064b061b0b690745354b1b051))).map Grid.toRows)
private def box23830_1_gram9_run0 : Option (Grid 12) := box23830_1_gram9_run0Rows.map Grid.ofRows
private theorem box23830_1_gram9_run0_eq : (box23830_1_gram8_left.bind (run row23830Orientation.signs 28 0x867576a476527532743286b165b164b061b0b690324064a774a676a4425390437652753265b14351405194b064b061b0b690745354b1b051)) = box23830_1_gram9_run0 := by decide +kernel

private theorem box23830_1_gram9_run : box23830_1_gram8_left.bind (run row23830Orientation.signs 28 0x867576a476527532743286b165b164b061b0b690324064a774a676a4425390437652753265b14351405194b064b061b0b690745354b1b051) = box23830_1_gram9_run0 :=
  box23830_1_gram9_run0_eq

def box23830_1_gram9 : Tree 12 := .close 28 0x867576a476527532743286b165b164b061b0b690324064a774a676a4425390437652753265b14351405194b064b061b0b690745354b1b051
private theorem box23830_1_gram9_checked : box23830_1_gram9.checkToFrom row23830Orientation.signs (fun _ => false) box23830_1_gram8_left = true :=
  Tree.checkToFrom_close_eq box23830_1_gram9_run (by decide +kernel)

private def box23830_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_1_gram8_right.bind (run row23830Orientation.signs 32 0x85767685867576a4867265727532743286b1654164b061b0b690324086b964a774a6738576a474538253425390437652753243514051654194b064b061b0b690324073854253753254b1b051))).map Grid.toRows)
private def box23830_1_gram10_run0 : Option (Grid 12) := box23830_1_gram10_run0Rows.map Grid.ofRows
private theorem box23830_1_gram10_run0_eq : (box23830_1_gram8_right.bind (run row23830Orientation.signs 32 0x85767685867576a4867265727532743286b1654164b061b0b690324086b964a774a6738576a474538253425390437652753243514051654194b064b061b0b690324073854253753254b1b051)) = box23830_1_gram10_run0 := by decide +kernel

private def box23830_1_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_1_gram10_run0.bind (run row23830Orientation.signs 6 0x85767685867576a486726572))).map Grid.toRows)
private def box23830_1_gram10_run32 : Option (Grid 12) := box23830_1_gram10_run32Rows.map Grid.ofRows
private theorem box23830_1_gram10_run32_eq : (box23830_1_gram10_run0.bind (run row23830Orientation.signs 6 0x85767685867576a486726572)) = box23830_1_gram10_run32 := by decide +kernel

private theorem box23830_1_gram10_run : box23830_1_gram8_right.bind (run row23830Orientation.signs 38 0x85767685867576a4867265727532743286b1654164b061b0b690324086b964a774a6738576a474538253425390437652753243514051654194b064b061b0b690324073854253753254b1b051) = box23830_1_gram10_run32 :=
  run_from_eq row23830Orientation.signs 32 6 0x85767685867576a4867265727532743286b1654164b061b0b690324086b964a774a6738576a474538253425390437652753243514051654194b064b061b0b690324073854253753254b1b051 box23830_1_gram10_run0_eq (box23830_1_gram10_run32_eq)

def box23830_1_gram10 : Tree 12 := .close 38 0x85767685867576a4867265727532743286b1654164b061b0b690324086b964a774a6738576a474538253425390437652753243514051654194b064b061b0b690324073854253753254b1b051
private theorem box23830_1_gram10_checked : box23830_1_gram10.checkToFrom row23830Orientation.signs (fun _ => false) box23830_1_gram8_right = true :=
  Tree.checkToFrom_close_eq box23830_1_gram10_run (by decide +kernel)

def box23830_1_gram8 : Tree 12 := .split 20 0x6490321086b973859043753294b0b690738521539043753294b0321021534351b051405121505310 1 11 (74007615705495) box23830_1_gram9 box23830_1_gram10
private theorem box23830_1_gram8_checked : box23830_1_gram8.checkToFrom row23830Orientation.signs (fun _ => false) box23830_1_gram6_right = true :=
  Tree.checkToFrom_split_eq box23830_1_gram8_run box23830_1_gram8_left_eq box23830_1_gram8_right_eq box23830_1_gram9_checked box23830_1_gram10_checked

def box23830_1_gram6 : Tree 12 := .split 1 0x54b1 0 5 (182928770499391) box23830_1_gram7 box23830_1_gram8
private theorem box23830_1_gram6_checked : box23830_1_gram6.checkToFrom row23830Orientation.signs (fun _ => false) box23830_1_gram5_left = true :=
  Tree.checkToFrom_split_eq box23830_1_gram6_run box23830_1_gram6_left_eq box23830_1_gram6_right_eq box23830_1_gram7_checked box23830_1_gram8_checked

private def box23830_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_1_gram5_right.bind (run row23830Orientation.signs 2 0x405154b1))).map Grid.toRows)
private def box23830_1_gram11_run0 : Option (Grid 12) := box23830_1_gram11_run0Rows.map Grid.ofRows
private theorem box23830_1_gram11_run0_eq : (box23830_1_gram5_right.bind (run row23830Orientation.signs 2 0x405154b1)) = box23830_1_gram11_run0 := by decide +kernel

private theorem box23830_1_gram11_run : box23830_1_gram5_right.bind (run row23830Orientation.signs 2 0x405154b1) = box23830_1_gram11_run0 :=
  box23830_1_gram11_run0_eq

private def box23830_1_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_1_gram11_run0 0 0 0 5 (182928770499391) false).map Grid.toRows)
private def box23830_1_gram11_left : Option (Grid 12) := box23830_1_gram11_leftRows.map Grid.ofRows
private theorem box23830_1_gram11_left_eq : splitChild? row23830Orientation.signs box23830_1_gram11_run0 0 0 0 5 (182928770499391) false = box23830_1_gram11_left := by decide +kernel

private def box23830_1_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_1_gram11_run0 0 0 0 5 (182928770499391) true).map Grid.toRows)
private def box23830_1_gram11_right : Option (Grid 12) := box23830_1_gram11_rightRows.map Grid.ofRows
private theorem box23830_1_gram11_right_eq : splitChild? row23830Orientation.signs box23830_1_gram11_run0 0 0 0 5 (182928770499391) true = box23830_1_gram11_right := by decide +kernel

private def box23830_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_1_gram11_left.bind (run row23830Orientation.signs 29 0x94a6a940a07270323210a276738576a4745321537053765275326541649032107385753294b061b0b6902130321073854351b051405121505310))).map Grid.toRows)
private def box23830_1_gram12_run0 : Option (Grid 12) := box23830_1_gram12_run0Rows.map Grid.ofRows
private theorem box23830_1_gram12_run0_eq : (box23830_1_gram11_left.bind (run row23830Orientation.signs 29 0x94a6a940a07270323210a276738576a4745321537053765275326541649032107385753294b061b0b6902130321073854351b051405121505310)) = box23830_1_gram12_run0 := by decide +kernel

private theorem box23830_1_gram12_run : box23830_1_gram11_left.bind (run row23830Orientation.signs 29 0x94a6a940a07270323210a276738576a4745321537053765275326541649032107385753294b061b0b6902130321073854351b051405121505310) = box23830_1_gram12_run0 :=
  box23830_1_gram12_run0_eq

def box23830_1_gram12 : Tree 12 := .close 29 0x94a6a940a07270323210a276738576a4745321537053765275326541649032107385753294b061b0b6902130321073854351b051405121505310
private theorem box23830_1_gram12_checked : box23830_1_gram12.checkToFrom row23830Orientation.signs (fun _ => false) box23830_1_gram11_left = true :=
  Tree.checkToFrom_close_eq box23830_1_gram12_run (by decide +kernel)

private def box23830_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_1_gram11_right.bind (run row23830Orientation.signs 11 0x32107385215375327385753232102153435121505310))).map Grid.toRows)
private def box23830_1_gram13_run0 : Option (Grid 12) := box23830_1_gram13_run0Rows.map Grid.ofRows
private theorem box23830_1_gram13_run0_eq : (box23830_1_gram11_right.bind (run row23830Orientation.signs 11 0x32107385215375327385753232102153435121505310)) = box23830_1_gram13_run0 := by decide +kernel

private theorem box23830_1_gram13_run : box23830_1_gram11_right.bind (run row23830Orientation.signs 11 0x32107385215375327385753232102153435121505310) = box23830_1_gram13_run0 :=
  box23830_1_gram13_run0_eq

private def box23830_1_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_1_gram13_run0 0 0 1 11 (97738368295837) false).map Grid.toRows)
private def box23830_1_gram13_left : Option (Grid 12) := box23830_1_gram13_leftRows.map Grid.ofRows
private theorem box23830_1_gram13_left_eq : splitChild? row23830Orientation.signs box23830_1_gram13_run0 0 0 1 11 (97738368295837) false = box23830_1_gram13_left := by decide +kernel

private def box23830_1_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_1_gram13_run0 0 0 1 11 (97738368295837) true).map Grid.toRows)
private def box23830_1_gram13_right : Option (Grid 12) := box23830_1_gram13_rightRows.map Grid.ofRows
private theorem box23830_1_gram13_right_eq : splitChild? row23830Orientation.signs box23830_1_gram13_run0 0 0 1 11 (97738368295837) true = box23830_1_gram13_right := by decide +kernel

private def box23830_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_1_gram13_left.bind (run row23830Orientation.signs 32 0xa794a96474539743976276527532654194b064b061b0b690b6409240324064a742a774a6a27676a497837453425390437652753298b143514051654194b064b061b0b6907385753254b1b051))).map Grid.toRows)
private def box23830_1_gram14_run0 : Option (Grid 12) := box23830_1_gram14_run0Rows.map Grid.ofRows
private theorem box23830_1_gram14_run0_eq : (box23830_1_gram13_left.bind (run row23830Orientation.signs 32 0xa794a96474539743976276527532654194b064b061b0b690b6409240324064a742a774a6a27676a497837453425390437652753298b143514051654194b064b061b0b6907385753254b1b051)) = box23830_1_gram14_run0 := by decide +kernel

private def box23830_1_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_1_gram14_run0.bind (run row23830Orientation.signs 6 0xa794a9647453974397627652))).map Grid.toRows)
private def box23830_1_gram14_run32 : Option (Grid 12) := box23830_1_gram14_run32Rows.map Grid.ofRows
private theorem box23830_1_gram14_run32_eq : (box23830_1_gram14_run0.bind (run row23830Orientation.signs 6 0xa794a9647453974397627652)) = box23830_1_gram14_run32 := by decide +kernel

private theorem box23830_1_gram14_run : box23830_1_gram13_left.bind (run row23830Orientation.signs 38 0xa794a96474539743976276527532654194b064b061b0b690b6409240324064a742a774a6a27676a497837453425390437652753298b143514051654194b064b061b0b6907385753254b1b051) = box23830_1_gram14_run32 :=
  run_from_eq row23830Orientation.signs 32 6 0xa794a96474539743976276527532654194b064b061b0b690b6409240324064a742a774a6a27676a497837453425390437652753298b143514051654194b064b061b0b6907385753254b1b051 box23830_1_gram14_run0_eq (box23830_1_gram14_run32_eq)

def box23830_1_gram14 : Tree 12 := .close 38 0xa794a96474539743976276527532654194b064b061b0b690b6409240324064a742a774a6a27676a497837453425390437652753298b143514051654194b064b061b0b6907385753254b1b051
private theorem box23830_1_gram14_checked : box23830_1_gram14.checkToFrom row23830Orientation.signs (fun _ => false) box23830_1_gram13_left = true :=
  Tree.checkToFrom_close_eq box23830_1_gram14_run (by decide +kernel)

private def box23830_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_1_gram13_right.bind (run row23830Orientation.signs 30 0x60a4a094a964a072a04264b064a742a774a6a27676a470949783745397627652753243514051654194b064b061b0b690924076a47453425354b1b051))).map Grid.toRows)
private def box23830_1_gram15_run0 : Option (Grid 12) := box23830_1_gram15_run0Rows.map Grid.ofRows
private theorem box23830_1_gram15_run0_eq : (box23830_1_gram13_right.bind (run row23830Orientation.signs 30 0x60a4a094a964a072a04264b064a742a774a6a27676a470949783745397627652753243514051654194b064b061b0b690924076a47453425354b1b051)) = box23830_1_gram15_run0 := by decide +kernel

private theorem box23830_1_gram15_run : box23830_1_gram13_right.bind (run row23830Orientation.signs 30 0x60a4a094a964a072a04264b064a742a774a6a27676a470949783745397627652753243514051654194b064b061b0b690924076a47453425354b1b051) = box23830_1_gram15_run0 :=
  box23830_1_gram15_run0_eq

def box23830_1_gram15 : Tree 12 := .close 30 0x60a4a094a964a072a04264b064a742a774a6a27676a470949783745397627652753243514051654194b064b061b0b690924076a47453425354b1b051
private theorem box23830_1_gram15_checked : box23830_1_gram15.checkToFrom row23830Orientation.signs (fun _ => false) box23830_1_gram13_right = true :=
  Tree.checkToFrom_close_eq box23830_1_gram15_run (by decide +kernel)

def box23830_1_gram13 : Tree 12 := .split 11 0x32107385215375327385753232102153435121505310 1 11 (97738368295837) box23830_1_gram14 box23830_1_gram15
private theorem box23830_1_gram13_checked : box23830_1_gram13.checkToFrom row23830Orientation.signs (fun _ => false) box23830_1_gram11_right = true :=
  Tree.checkToFrom_split_eq box23830_1_gram13_run box23830_1_gram13_left_eq box23830_1_gram13_right_eq box23830_1_gram14_checked box23830_1_gram15_checked

def box23830_1_gram11 : Tree 12 := .split 2 0x405154b1 0 5 (182928770499391) box23830_1_gram12 box23830_1_gram13
private theorem box23830_1_gram11_checked : box23830_1_gram11.checkToFrom row23830Orientation.signs (fun _ => false) box23830_1_gram5_right = true :=
  Tree.checkToFrom_split_eq box23830_1_gram11_run box23830_1_gram11_left_eq box23830_1_gram11_right_eq box23830_1_gram12_checked box23830_1_gram13_checked

def box23830_1_gram5 : Tree 12 := .split 0 0x0 1 11 (85872992000666) box23830_1_gram6 box23830_1_gram11
private theorem box23830_1_gram5_checked : box23830_1_gram5.checkToFrom row23830Orientation.signs (fun _ => false) box23830_1_gram3_right = true :=
  Tree.checkToFrom_split_eq box23830_1_gram5_run box23830_1_gram5_left_eq box23830_1_gram5_right_eq box23830_1_gram6_checked box23830_1_gram11_checked

def box23830_1_gram3 : Tree 12 := .split 1 0x54b1 0 5 (161330786046403) box23830_1_gram4 box23830_1_gram5
private theorem box23830_1_gram3_checked : box23830_1_gram3.checkToFrom row23830Orientation.signs (fun _ => false) box23830_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box23830_1_gram3_run box23830_1_gram3_left_eq box23830_1_gram3_right_eq box23830_1_gram4_checked box23830_1_gram5_checked

def box23830_1_gram1 : Tree 12 := .split 27 0x738575324251502121303210738521537532321073857532213032107385215375322130321073852153753221303210215321303210 1 11 (62142239410324) box23830_1_gram2 box23830_1_gram3
theorem box23830_1_gram1_checked : box23830_1_gram1.checkToFrom row23830Orientation.signs (fun _ => false) box23830_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box23830_1_gram1_run box23830_1_gram1_left_eq box23830_1_gram1_right_eq box23830_1_gram2_checked box23830_1_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
