module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box00.Bounds

/-! # Gram checks for row 23830 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23830_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_0_gram0_left.bind (run row23830Orientation.signs 19 0x4251502121303210738521537532213032107385215375322130321073852153753221303210))).map Grid.toRows)
private def box23830_0_gram1_run0 : Option (Grid 12) := box23830_0_gram1_run0Rows.map Grid.ofRows
private theorem box23830_0_gram1_run0_eq : (box23830_0_gram0_left.bind (run row23830Orientation.signs 19 0x4251502121303210738521537532213032107385215375322130321073852153753221303210)) = box23830_0_gram1_run0 := by decide +kernel

private theorem box23830_0_gram1_run : box23830_0_gram0_left.bind (run row23830Orientation.signs 19 0x4251502121303210738521537532213032107385215375322130321073852153753221303210) = box23830_0_gram1_run0 :=
  box23830_0_gram1_run0_eq

private def box23830_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_0_gram1_run0 0 0 1 11 (61246738316794) false).map Grid.toRows)
private def box23830_0_gram1_left : Option (Grid 12) := box23830_0_gram1_leftRows.map Grid.ofRows
private theorem box23830_0_gram1_left_eq : splitChild? row23830Orientation.signs box23830_0_gram1_run0 0 0 1 11 (61246738316794) false = box23830_0_gram1_left := by decide +kernel

private def box23830_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_0_gram1_run0 0 0 1 11 (61246738316794) true).map Grid.toRows)
private def box23830_0_gram1_right : Option (Grid 12) := box23830_0_gram1_rightRows.map Grid.ofRows
private theorem box23830_0_gram1_right_eq : splitChild? row23830Orientation.signs box23830_0_gram1_run0 0 0 1 11 (61246738316794) true = box23830_0_gram1_right := by decide +kernel

private def box23830_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_0_gram1_left.bind (run row23830Orientation.signs 32 0x64a774a67685867576a486727532743286b165b1432161b0b6903240213064a761b57685738576a4b15482534253867276427532743286b165b154b1b0514321502161b0b6903240213061b5738576a4b1548253425386427532743284b154b1b05143215021b690324021307385b15482534253753254b1b05143213240b154425354b184514321b640b154425354b1b041))).map Grid.toRows)
private def box23830_0_gram2_run0 : Option (Grid 12) := box23830_0_gram2_run0Rows.map Grid.ofRows
private theorem box23830_0_gram2_run0_eq : (box23830_0_gram1_left.bind (run row23830Orientation.signs 32 0x64a774a67685867576a486727532743286b165b1432161b0b6903240213064a761b57685738576a4b15482534253867276427532743286b165b154b1b0514321502161b0b6903240213061b5738576a4b1548253425386427532743284b154b1b05143215021b690324021307385b15482534253753254b1b05143213240b154425354b184514321b640b154425354b1b041)) = box23830_0_gram2_run0 := by decide +kernel

private def box23830_0_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_0_gram2_run0.bind (run row23830Orientation.signs 32 0x64a774a67685867576a486727532743286b165b1432161b0b6903240213064a761b57685738576a4b15482534253867276427532743286b165b154b1b0514321502161b0b6903240213061b5738576a4b154))).map Grid.toRows)
private def box23830_0_gram2_run32 : Option (Grid 12) := box23830_0_gram2_run32Rows.map Grid.ofRows
private theorem box23830_0_gram2_run32_eq : (box23830_0_gram2_run0.bind (run row23830Orientation.signs 32 0x64a774a67685867576a486727532743286b165b1432161b0b6903240213064a761b57685738576a4b15482534253867276427532743286b165b154b1b0514321502161b0b6903240213061b5738576a4b154)) = box23830_0_gram2_run32 := by decide +kernel

private def box23830_0_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_0_gram2_run32.bind (run row23830Orientation.signs 9 0x64a774a67685867576a486727532743286b1))).map Grid.toRows)
private def box23830_0_gram2_run64 : Option (Grid 12) := box23830_0_gram2_run64Rows.map Grid.ofRows
private theorem box23830_0_gram2_run64_eq : (box23830_0_gram2_run32.bind (run row23830Orientation.signs 9 0x64a774a67685867576a486727532743286b1)) = box23830_0_gram2_run64 := by decide +kernel

private theorem box23830_0_gram2_run : box23830_0_gram1_left.bind (run row23830Orientation.signs 73 0x64a774a67685867576a486727532743286b165b1432161b0b6903240213064a761b57685738576a4b15482534253867276427532743286b165b154b1b0514321502161b0b6903240213061b5738576a4b1548253425386427532743284b154b1b05143215021b690324021307385b15482534253753254b1b05143213240b154425354b184514321b640b154425354b1b041) = box23830_0_gram2_run64 :=
  run_from_eq row23830Orientation.signs 32 41 0x64a774a67685867576a486727532743286b165b1432161b0b6903240213064a761b57685738576a4b15482534253867276427532743286b165b154b1b0514321502161b0b6903240213061b5738576a4b1548253425386427532743284b154b1b05143215021b690324021307385b15482534253753254b1b05143213240b154425354b184514321b640b154425354b1b041 box23830_0_gram2_run0_eq (run_from_eq row23830Orientation.signs 32 9 0x64a774a67685867576a486727532743286b165b1432161b0b6903240213064a761b57685738576a4b15482534253867276427532743286b165b154b1b0514321502161b0b6903240213061b5738576a4b154 box23830_0_gram2_run32_eq (box23830_0_gram2_run64_eq))

def box23830_0_gram2 : Tree 12 := .close 73 0x64a774a67685867576a486727532743286b165b1432161b0b6903240213064a761b57685738576a4b15482534253867276427532743286b165b154b1b0514321502161b0b6903240213061b5738576a4b1548253425386427532743284b154b1b05143215021b690324021307385b15482534253753254b1b05143213240b154425354b184514321b640b154425354b1b041
private theorem box23830_0_gram2_checked : box23830_0_gram2.checkToFrom row23830Orientation.signs (fun _ => false) box23830_0_gram1_left = true :=
  Tree.checkToFrom_close_eq box23830_0_gram2_run (by decide +kernel)

private def box23830_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_0_gram1_right.bind (run row23830Orientation.signs 2 0x845154b1))).map Grid.toRows)
private def box23830_0_gram3_run0 : Option (Grid 12) := box23830_0_gram3_run0Rows.map Grid.ofRows
private theorem box23830_0_gram3_run0_eq : (box23830_0_gram1_right.bind (run row23830Orientation.signs 2 0x845154b1)) = box23830_0_gram3_run0 := by decide +kernel

private theorem box23830_0_gram3_run : box23830_0_gram1_right.bind (run row23830Orientation.signs 2 0x845154b1) = box23830_0_gram3_run0 :=
  box23830_0_gram3_run0_eq

private def box23830_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_0_gram3_run0 0 0 0 5 (160921300411226) false).map Grid.toRows)
private def box23830_0_gram3_left : Option (Grid 12) := box23830_0_gram3_leftRows.map Grid.ofRows
private theorem box23830_0_gram3_left_eq : splitChild? row23830Orientation.signs box23830_0_gram3_run0 0 0 0 5 (160921300411226) false = box23830_0_gram3_left := by decide +kernel

private def box23830_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_0_gram3_run0 0 0 0 5 (160921300411226) true).map Grid.toRows)
private def box23830_0_gram3_right : Option (Grid 12) := box23830_0_gram3_rightRows.map Grid.ofRows
private theorem box23830_0_gram3_right_eq : splitChild? row23830Orientation.signs box23830_0_gram3_run0 0 0 0 5 (160921300411226) true = box23830_0_gram3_right := by decide +kernel

private def box23830_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_0_gram3_left.bind (run row23830Orientation.signs 32 0x76407420421064a7428774a676a48253705360727032745176b0b69084302130532053103210738576a4715380537053753271327032b7817451b05185315021215081302130532053103210738571538053753271328531502164902150213053104310321073857532405150212150213053203210738575328051502121505310))).map Grid.toRows)
private def box23830_0_gram4_run0 : Option (Grid 12) := box23830_0_gram4_run0Rows.map Grid.ofRows
private theorem box23830_0_gram4_run0_eq : (box23830_0_gram3_left.bind (run row23830Orientation.signs 32 0x76407420421064a7428774a676a48253705360727032745176b0b69084302130532053103210738576a4715380537053753271327032b7817451b05185315021215081302130532053103210738571538053753271328531502164902150213053104310321073857532405150212150213053203210738575328051502121505310)) = box23830_0_gram4_run0 := by decide +kernel

private def box23830_0_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_0_gram4_run0.bind (run row23830Orientation.signs 32 0x76407420421064a7428774a676a48253705360727032745176b0b69084302130532053103210738576a4715380537053753271327032b7817451b051853150212150))).map Grid.toRows)
private def box23830_0_gram4_run32 : Option (Grid 12) := box23830_0_gram4_run32Rows.map Grid.ofRows
private theorem box23830_0_gram4_run32_eq : (box23830_0_gram4_run0.bind (run row23830Orientation.signs 32 0x76407420421064a7428774a676a48253705360727032745176b0b69084302130532053103210738576a4715380537053753271327032b7817451b051853150212150)) = box23830_0_gram4_run32 := by decide +kernel

private def box23830_0_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_0_gram4_run32.bind (run row23830Orientation.signs 1 0x7640))).map Grid.toRows)
private def box23830_0_gram4_run64 : Option (Grid 12) := box23830_0_gram4_run64Rows.map Grid.ofRows
private theorem box23830_0_gram4_run64_eq : (box23830_0_gram4_run32.bind (run row23830Orientation.signs 1 0x7640)) = box23830_0_gram4_run64 := by decide +kernel

private theorem box23830_0_gram4_run : box23830_0_gram3_left.bind (run row23830Orientation.signs 65 0x76407420421064a7428774a676a48253705360727032745176b0b69084302130532053103210738576a4715380537053753271327032b7817451b05185315021215081302130532053103210738571538053753271328531502164902150213053104310321073857532405150212150213053203210738575328051502121505310) = box23830_0_gram4_run64 :=
  run_from_eq row23830Orientation.signs 32 33 0x76407420421064a7428774a676a48253705360727032745176b0b69084302130532053103210738576a4715380537053753271327032b7817451b05185315021215081302130532053103210738571538053753271328531502164902150213053104310321073857532405150212150213053203210738575328051502121505310 box23830_0_gram4_run0_eq (run_from_eq row23830Orientation.signs 32 1 0x76407420421064a7428774a676a48253705360727032745176b0b69084302130532053103210738576a4715380537053753271327032b7817451b051853150212150 box23830_0_gram4_run32_eq (box23830_0_gram4_run64_eq))

def box23830_0_gram4 : Tree 12 := .close 65 0x76407420421064a7428774a676a48253705360727032745176b0b69084302130532053103210738576a4715380537053753271327032b7817451b05185315021215081302130532053103210738571538053753271328531502164902150213053104310321073857532405150212150213053203210738575328051502121505310
private theorem box23830_0_gram4_checked : box23830_0_gram4.checkToFrom row23830Orientation.signs (fun _ => false) box23830_0_gram3_left = true :=
  Tree.checkToFrom_close_eq box23830_0_gram4_run (by decide +kernel)

private def box23830_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_0_gram3_right.bind (run row23830Orientation.signs 2 0x73857532))).map Grid.toRows)
private def box23830_0_gram5_run0 : Option (Grid 12) := box23830_0_gram5_run0Rows.map Grid.ofRows
private theorem box23830_0_gram5_run0_eq : (box23830_0_gram3_right.bind (run row23830Orientation.signs 2 0x73857532)) = box23830_0_gram5_run0 := by decide +kernel

private theorem box23830_0_gram5_run : box23830_0_gram3_right.bind (run row23830Orientation.signs 2 0x73857532) = box23830_0_gram5_run0 :=
  box23830_0_gram5_run0_eq

private def box23830_0_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_0_gram5_run0 0 0 1 11 (85065168438236) false).map Grid.toRows)
private def box23830_0_gram5_left : Option (Grid 12) := box23830_0_gram5_leftRows.map Grid.ofRows
private theorem box23830_0_gram5_left_eq : splitChild? row23830Orientation.signs box23830_0_gram5_run0 0 0 1 11 (85065168438236) false = box23830_0_gram5_left := by decide +kernel

private def box23830_0_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_0_gram5_run0 0 0 1 11 (85065168438236) true).map Grid.toRows)
private def box23830_0_gram5_right : Option (Grid 12) := box23830_0_gram5_rightRows.map Grid.ofRows
private theorem box23830_0_gram5_right_eq : splitChild? row23830Orientation.signs box23830_0_gram5_run0 0 0 1 11 (85065168438236) true = box23830_0_gram5_right := by decide +kernel

private def box23830_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_0_gram5_left.bind (run row23830Orientation.signs 6 0x7385425375327385753254b1))).map Grid.toRows)
private def box23830_0_gram6_run0 : Option (Grid 12) := box23830_0_gram6_run0Rows.map Grid.ofRows
private theorem box23830_0_gram6_run0_eq : (box23830_0_gram5_left.bind (run row23830Orientation.signs 6 0x7385425375327385753254b1)) = box23830_0_gram6_run0 := by decide +kernel

private theorem box23830_0_gram6_run : box23830_0_gram5_left.bind (run row23830Orientation.signs 6 0x7385425375327385753254b1) = box23830_0_gram6_run0 :=
  box23830_0_gram6_run0_eq

private def box23830_0_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_0_gram6_run0 0 0 0 5 (182539309728336) false).map Grid.toRows)
private def box23830_0_gram6_left : Option (Grid 12) := box23830_0_gram6_leftRows.map Grid.ofRows
private theorem box23830_0_gram6_left_eq : splitChild? row23830Orientation.signs box23830_0_gram6_run0 0 0 0 5 (182539309728336) false = box23830_0_gram6_left := by decide +kernel

private def box23830_0_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_0_gram6_run0 0 0 0 5 (182539309728336) true).map Grid.toRows)
private def box23830_0_gram6_right : Option (Grid 12) := box23830_0_gram6_rightRows.map Grid.ofRows
private theorem box23830_0_gram6_right_eq : splitChild? row23830Orientation.signs box23830_0_gram6_run0 0 0 0 5 (182539309728336) true = box23830_0_gram6_right := by decide +kernel

private def box23830_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_0_gram6_left.bind (run row23830Orientation.signs 32 0x85767685867576a474536572753286b176b1b7816541321061b864a771b674a661b57385867576a47453215386726572753276b1b78165416490b7602130321086b97385718576a4745382537153215370537532703294b064b061b0b690649021303210738575324351b05140514321325021505310))).map Grid.toRows)
private def box23830_0_gram7_run0 : Option (Grid 12) := box23830_0_gram7_run0Rows.map Grid.ofRows
private theorem box23830_0_gram7_run0_eq : (box23830_0_gram6_left.bind (run row23830Orientation.signs 32 0x85767685867576a474536572753286b176b1b7816541321061b864a771b674a661b57385867576a47453215386726572753276b1b78165416490b7602130321086b97385718576a4745382537153215370537532703294b064b061b0b690649021303210738575324351b05140514321325021505310)) = box23830_0_gram7_run0 := by decide +kernel

private def box23830_0_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_0_gram7_run0.bind (run row23830Orientation.signs 27 0x85767685867576a474536572753286b176b1b7816541321061b864a771b674a661b57385867576a47453215386726572753276b1b781))).map Grid.toRows)
private def box23830_0_gram7_run32 : Option (Grid 12) := box23830_0_gram7_run32Rows.map Grid.ofRows
private theorem box23830_0_gram7_run32_eq : (box23830_0_gram7_run0.bind (run row23830Orientation.signs 27 0x85767685867576a474536572753286b176b1b7816541321061b864a771b674a661b57385867576a47453215386726572753276b1b781)) = box23830_0_gram7_run32 := by decide +kernel

private theorem box23830_0_gram7_run : box23830_0_gram6_left.bind (run row23830Orientation.signs 59 0x85767685867576a474536572753286b176b1b7816541321061b864a771b674a661b57385867576a47453215386726572753276b1b78165416490b7602130321086b97385718576a4745382537153215370537532703294b064b061b0b690649021303210738575324351b05140514321325021505310) = box23830_0_gram7_run32 :=
  run_from_eq row23830Orientation.signs 32 27 0x85767685867576a474536572753286b176b1b7816541321061b864a771b674a661b57385867576a47453215386726572753276b1b78165416490b7602130321086b97385718576a4745382537153215370537532703294b064b061b0b690649021303210738575324351b05140514321325021505310 box23830_0_gram7_run0_eq (box23830_0_gram7_run32_eq)

def box23830_0_gram7 : Tree 12 := .close 59 0x85767685867576a474536572753286b176b1b7816541321061b864a771b674a661b57385867576a47453215386726572753276b1b78165416490b7602130321086b97385718576a4745382537153215370537532703294b064b061b0b690649021303210738575324351b05140514321325021505310
private theorem box23830_0_gram7_checked : box23830_0_gram7.checkToFrom row23830Orientation.signs (fun _ => false) box23830_0_gram6_left = true :=
  Tree.checkToFrom_close_eq box23830_0_gram7_run (by decide +kernel)

private def box23830_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_0_gram6_right.bind (run row23830Orientation.signs 27 0xb6906490321086b9738576a47453825321539043753294b0b690649073859043753294b032102153904394b04351b051405121505310))).map Grid.toRows)
private def box23830_0_gram8_run0 : Option (Grid 12) := box23830_0_gram8_run0Rows.map Grid.ofRows
private theorem box23830_0_gram8_run0_eq : (box23830_0_gram6_right.bind (run row23830Orientation.signs 27 0xb6906490321086b9738576a47453825321539043753294b0b690649073859043753294b032102153904394b04351b051405121505310)) = box23830_0_gram8_run0 := by decide +kernel

private theorem box23830_0_gram8_run : box23830_0_gram6_right.bind (run row23830Orientation.signs 27 0xb6906490321086b9738576a47453825321539043753294b0b690649073859043753294b032102153904394b04351b051405121505310) = box23830_0_gram8_run0 :=
  box23830_0_gram8_run0_eq

private def box23830_0_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_0_gram8_run0 0 0 1 11 (73155953377515) false).map Grid.toRows)
private def box23830_0_gram8_left : Option (Grid 12) := box23830_0_gram8_leftRows.map Grid.ofRows
private theorem box23830_0_gram8_left_eq : splitChild? row23830Orientation.signs box23830_0_gram8_run0 0 0 1 11 (73155953377515) false = box23830_0_gram8_left := by decide +kernel

private def box23830_0_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_0_gram8_run0 0 0 1 11 (73155953377515) true).map Grid.toRows)
private def box23830_0_gram8_right : Option (Grid 12) := box23830_0_gram8_rightRows.map Grid.ofRows
private theorem box23830_0_gram8_right_eq : splitChild? row23830Orientation.signs box23830_0_gram8_run0 0 0 1 11 (73155953377515) true = box23830_0_gram8_right := by decide +kernel

private def box23830_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_0_gram8_left.bind (run row23830Orientation.signs 28 0x85767685867576a465727532743286b165b1435164b061b0b690324064a774a661b576a474534253867265727652753265b154b1b05161b0))).map Grid.toRows)
private def box23830_0_gram9_run0 : Option (Grid 12) := box23830_0_gram9_run0Rows.map Grid.ofRows
private theorem box23830_0_gram9_run0_eq : (box23830_0_gram8_left.bind (run row23830Orientation.signs 28 0x85767685867576a465727532743286b165b1435164b061b0b690324064a774a661b576a474534253867265727652753265b154b1b05161b0)) = box23830_0_gram9_run0 := by decide +kernel

private theorem box23830_0_gram9_run : box23830_0_gram8_left.bind (run row23830Orientation.signs 28 0x85767685867576a465727532743286b165b1435164b061b0b690324064a774a661b576a474534253867265727652753265b154b1b05161b0) = box23830_0_gram9_run0 :=
  box23830_0_gram9_run0_eq

def box23830_0_gram9 : Tree 12 := .close 28 0x85767685867576a465727532743286b165b1435164b061b0b690324064a774a661b576a474534253867265727652753265b154b1b05161b0
private theorem box23830_0_gram9_checked : box23830_0_gram9.checkToFrom row23830Orientation.signs (fun _ => false) box23830_0_gram8_left = true :=
  Tree.checkToFrom_close_eq box23830_0_gram9_run (by decide +kernel)

private def box23830_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_0_gram8_right.bind (run row23830Orientation.signs 27 0xa974a964974364b0b690946064a774a676a497837453904397627652753243514051654194b064b061b0b69092407385753254b1b051))).map Grid.toRows)
private def box23830_0_gram10_run0 : Option (Grid 12) := box23830_0_gram10_run0Rows.map Grid.ofRows
private theorem box23830_0_gram10_run0_eq : (box23830_0_gram8_right.bind (run row23830Orientation.signs 27 0xa974a964974364b0b690946064a774a676a497837453904397627652753243514051654194b064b061b0b69092407385753254b1b051)) = box23830_0_gram10_run0 := by decide +kernel

private theorem box23830_0_gram10_run : box23830_0_gram8_right.bind (run row23830Orientation.signs 27 0xa974a964974364b0b690946064a774a676a497837453904397627652753243514051654194b064b061b0b69092407385753254b1b051) = box23830_0_gram10_run0 :=
  box23830_0_gram10_run0_eq

def box23830_0_gram10 : Tree 12 := .close 27 0xa974a964974364b0b690946064a774a676a497837453904397627652753243514051654194b064b061b0b69092407385753254b1b051
private theorem box23830_0_gram10_checked : box23830_0_gram10.checkToFrom row23830Orientation.signs (fun _ => false) box23830_0_gram8_right = true :=
  Tree.checkToFrom_close_eq box23830_0_gram10_run (by decide +kernel)

def box23830_0_gram8 : Tree 12 := .split 27 0xb6906490321086b9738576a47453825321539043753294b0b690649073859043753294b032102153904394b04351b051405121505310 1 11 (73155953377515) box23830_0_gram9 box23830_0_gram10
private theorem box23830_0_gram8_checked : box23830_0_gram8.checkToFrom row23830Orientation.signs (fun _ => false) box23830_0_gram6_right = true :=
  Tree.checkToFrom_split_eq box23830_0_gram8_run box23830_0_gram8_left_eq box23830_0_gram8_right_eq box23830_0_gram9_checked box23830_0_gram10_checked

def box23830_0_gram6 : Tree 12 := .split 6 0x7385425375327385753254b1 0 5 (182539309728336) box23830_0_gram7 box23830_0_gram8
private theorem box23830_0_gram6_checked : box23830_0_gram6.checkToFrom row23830Orientation.signs (fun _ => false) box23830_0_gram5_left = true :=
  Tree.checkToFrom_split_eq box23830_0_gram6_run box23830_0_gram6_left_eq box23830_0_gram6_right_eq box23830_0_gram7_checked box23830_0_gram8_checked

private def box23830_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_0_gram5_right.bind (run row23830Orientation.signs 4 0x4051b69054b1b051))).map Grid.toRows)
private def box23830_0_gram11_run0 : Option (Grid 12) := box23830_0_gram11_run0Rows.map Grid.ofRows
private theorem box23830_0_gram11_run0_eq : (box23830_0_gram5_right.bind (run row23830Orientation.signs 4 0x4051b69054b1b051)) = box23830_0_gram11_run0 := by decide +kernel

private theorem box23830_0_gram11_run : box23830_0_gram5_right.bind (run row23830Orientation.signs 4 0x4051b69054b1b051) = box23830_0_gram11_run0 :=
  box23830_0_gram11_run0_eq

private def box23830_0_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_0_gram11_run0 0 0 0 5 (182539309728336) false).map Grid.toRows)
private def box23830_0_gram11_left : Option (Grid 12) := box23830_0_gram11_leftRows.map Grid.ofRows
private theorem box23830_0_gram11_left_eq : splitChild? row23830Orientation.signs box23830_0_gram11_run0 0 0 0 5 (182539309728336) false = box23830_0_gram11_left := by decide +kernel

private def box23830_0_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_0_gram11_run0 0 0 0 5 (182539309728336) true).map Grid.toRows)
private def box23830_0_gram11_right : Option (Grid 12) := box23830_0_gram11_rightRows.map Grid.ofRows
private theorem box23830_0_gram11_right_eq : splitChild? row23830Orientation.signs box23830_0_gram11_run0 0 0 0 5 (182539309728336) true = box23830_0_gram11_right := by decide +kernel

private def box23830_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_0_gram11_left.bind (run row23830Orientation.signs 18 0x94a6a940a0727032a276738576a474537053753294b064b0b69073854351b05140515310))).map Grid.toRows)
private def box23830_0_gram12_run0 : Option (Grid 12) := box23830_0_gram12_run0Rows.map Grid.ofRows
private theorem box23830_0_gram12_run0_eq : (box23830_0_gram11_left.bind (run row23830Orientation.signs 18 0x94a6a940a0727032a276738576a474537053753294b064b0b69073854351b05140515310)) = box23830_0_gram12_run0 := by decide +kernel

private theorem box23830_0_gram12_run : box23830_0_gram11_left.bind (run row23830Orientation.signs 18 0x94a6a940a0727032a276738576a474537053753294b064b0b69073854351b05140515310) = box23830_0_gram12_run0 :=
  box23830_0_gram12_run0_eq

def box23830_0_gram12 : Tree 12 := .close 18 0x94a6a940a0727032a276738576a474537053753294b064b0b69073854351b05140515310
private theorem box23830_0_gram12_checked : box23830_0_gram12.checkToFrom row23830Orientation.signs (fun _ => false) box23830_0_gram11_left = true :=
  Tree.checkToFrom_close_eq box23830_0_gram12_run (by decide +kernel)

private def box23830_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_0_gram11_right.bind (run row23830Orientation.signs 18 0x3210738576a47453215375327385753265416490321094b061b021534351b05121505310))).map Grid.toRows)
private def box23830_0_gram13_run0 : Option (Grid 12) := box23830_0_gram13_run0Rows.map Grid.ofRows
private theorem box23830_0_gram13_run0_eq : (box23830_0_gram11_right.bind (run row23830Orientation.signs 18 0x3210738576a47453215375327385753265416490321094b061b021534351b05121505310)) = box23830_0_gram13_run0 := by decide +kernel

private theorem box23830_0_gram13_run : box23830_0_gram11_right.bind (run row23830Orientation.signs 18 0x3210738576a47453215375327385753265416490321094b061b021534351b05121505310) = box23830_0_gram13_run0 :=
  box23830_0_gram13_run0_eq

private def box23830_0_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_0_gram13_run0 0 0 1 11 (96974383498957) false).map Grid.toRows)
private def box23830_0_gram13_left : Option (Grid 12) := box23830_0_gram13_leftRows.map Grid.ofRows
private theorem box23830_0_gram13_left_eq : splitChild? row23830Orientation.signs box23830_0_gram13_run0 0 0 1 11 (96974383498957) false = box23830_0_gram13_left := by decide +kernel

private def box23830_0_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_0_gram13_run0 0 0 1 11 (96974383498957) true).map Grid.toRows)
private def box23830_0_gram13_right : Option (Grid 12) := box23830_0_gram13_rightRows.map Grid.ofRows
private theorem box23830_0_gram13_right_eq : splitChild? row23830Orientation.signs box23830_0_gram13_run0 0 0 1 11 (96974383498957) true = box23830_0_gram13_right := by decide +kernel

private def box23830_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_0_gram13_left.bind (run row23830Orientation.signs 22 0x74a676a4745376524351654164b061b0b69064a774a661b5738576a4745365727652753254b1b051654161b0))).map Grid.toRows)
private def box23830_0_gram14_run0 : Option (Grid 12) := box23830_0_gram14_run0Rows.map Grid.ofRows
private theorem box23830_0_gram14_run0_eq : (box23830_0_gram13_left.bind (run row23830Orientation.signs 22 0x74a676a4745376524351654164b061b0b69064a774a661b5738576a4745365727652753254b1b051654161b0)) = box23830_0_gram14_run0 := by decide +kernel

private theorem box23830_0_gram14_run : box23830_0_gram13_left.bind (run row23830Orientation.signs 22 0x74a676a4745376524351654164b061b0b69064a774a661b5738576a4745365727652753254b1b051654161b0) = box23830_0_gram14_run0 :=
  box23830_0_gram14_run0_eq

def box23830_0_gram14 : Tree 12 := .close 22 0x74a676a4745376524351654164b061b0b69064a774a661b5738576a4745365727652753254b1b051654161b0
private theorem box23830_0_gram14_checked : box23830_0_gram14.checkToFrom row23830Orientation.signs (fun _ => false) box23830_0_gram13_left = true :=
  Tree.checkToFrom_close_eq box23830_0_gram14_run (by decide +kernel)

private def box23830_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_0_gram13_right.bind (run row23830Orientation.signs 16 0x64a774a676a4745376524351654164b061b0b69064a776a47453765254b1b051))).map Grid.toRows)
private def box23830_0_gram15_run0 : Option (Grid 12) := box23830_0_gram15_run0Rows.map Grid.ofRows
private theorem box23830_0_gram15_run0_eq : (box23830_0_gram13_right.bind (run row23830Orientation.signs 16 0x64a774a676a4745376524351654164b061b0b69064a776a47453765254b1b051)) = box23830_0_gram15_run0 := by decide +kernel

private theorem box23830_0_gram15_run : box23830_0_gram13_right.bind (run row23830Orientation.signs 16 0x64a774a676a4745376524351654164b061b0b69064a776a47453765254b1b051) = box23830_0_gram15_run0 :=
  box23830_0_gram15_run0_eq

def box23830_0_gram15 : Tree 12 := .close 16 0x64a774a676a4745376524351654164b061b0b69064a776a47453765254b1b051
private theorem box23830_0_gram15_checked : box23830_0_gram15.checkToFrom row23830Orientation.signs (fun _ => false) box23830_0_gram13_right = true :=
  Tree.checkToFrom_close_eq box23830_0_gram15_run (by decide +kernel)

def box23830_0_gram13 : Tree 12 := .split 18 0x3210738576a47453215375327385753265416490321094b061b021534351b05121505310 1 11 (96974383498957) box23830_0_gram14 box23830_0_gram15
private theorem box23830_0_gram13_checked : box23830_0_gram13.checkToFrom row23830Orientation.signs (fun _ => false) box23830_0_gram11_right = true :=
  Tree.checkToFrom_split_eq box23830_0_gram13_run box23830_0_gram13_left_eq box23830_0_gram13_right_eq box23830_0_gram14_checked box23830_0_gram15_checked

def box23830_0_gram11 : Tree 12 := .split 4 0x4051b69054b1b051 0 5 (182539309728336) box23830_0_gram12 box23830_0_gram13
private theorem box23830_0_gram11_checked : box23830_0_gram11.checkToFrom row23830Orientation.signs (fun _ => false) box23830_0_gram5_right = true :=
  Tree.checkToFrom_split_eq box23830_0_gram11_run box23830_0_gram11_left_eq box23830_0_gram11_right_eq box23830_0_gram12_checked box23830_0_gram13_checked

def box23830_0_gram5 : Tree 12 := .split 2 0x73857532 1 11 (85065168438236) box23830_0_gram6 box23830_0_gram11
private theorem box23830_0_gram5_checked : box23830_0_gram5.checkToFrom row23830Orientation.signs (fun _ => false) box23830_0_gram3_right = true :=
  Tree.checkToFrom_split_eq box23830_0_gram5_run box23830_0_gram5_left_eq box23830_0_gram5_right_eq box23830_0_gram6_checked box23830_0_gram11_checked

def box23830_0_gram3 : Tree 12 := .split 2 0x845154b1 0 5 (160921300411226) box23830_0_gram4 box23830_0_gram5
private theorem box23830_0_gram3_checked : box23830_0_gram3.checkToFrom row23830Orientation.signs (fun _ => false) box23830_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box23830_0_gram3_run box23830_0_gram3_left_eq box23830_0_gram3_right_eq box23830_0_gram4_checked box23830_0_gram5_checked

def box23830_0_gram1 : Tree 12 := .split 19 0x4251502121303210738521537532213032107385215375322130321073852153753221303210 1 11 (61246738316794) box23830_0_gram2 box23830_0_gram3
theorem box23830_0_gram1_checked : box23830_0_gram1.checkToFrom row23830Orientation.signs (fun _ => false) box23830_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box23830_0_gram1_run box23830_0_gram1_left_eq box23830_0_gram1_right_eq box23830_0_gram2_checked box23830_0_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
