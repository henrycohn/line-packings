module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21109Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row21109Box08.Bounds

/-! # Gram checks for row 21109 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21109_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_8_gram3_left.bind (run row21109Orientation.signs 13 0x864063406052614065436340605265436340605265436340b083))).map Grid.toRows)
private def box21109_8_gram4_run0 : Option (Grid 12) := box21109_8_gram4_run0Rows.map Grid.ofRows
private theorem box21109_8_gram4_run0_eq : (box21109_8_gram3_left.bind (run row21109Orientation.signs 13 0x864063406052614065436340605265436340605265436340b083)) = box21109_8_gram4_run0 := by decide +kernel

private theorem box21109_8_gram4_run : box21109_8_gram3_left.bind (run row21109Orientation.signs 13 0x864063406052614065436340605265436340605265436340b083) = box21109_8_gram4_run0 :=
  box21109_8_gram4_run0_eq

private def box21109_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_8_gram4_run0 0 0 0 7 (159387131376236) false).map Grid.toRows)
private def box21109_8_gram4_left : Option (Grid 12) := box21109_8_gram4_leftRows.map Grid.ofRows
private theorem box21109_8_gram4_left_eq : splitChild? row21109Orientation.signs box21109_8_gram4_run0 0 0 0 7 (159387131376236) false = box21109_8_gram4_left := by decide +kernel

private def box21109_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_8_gram4_run0 0 0 0 7 (159387131376236) true).map Grid.toRows)
private def box21109_8_gram4_right : Option (Grid 12) := box21109_8_gram4_rightRows.map Grid.ofRows
private theorem box21109_8_gram4_right_eq : splitChild? row21109Orientation.signs box21109_8_gram4_run0 0 0 0 7 (159387131376236) true = box21109_8_gram4_right := by decide +kernel

private def box21109_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_8_gram4_left.bind (run row21109Orientation.signs 32 0x86baa6b8b4a890b7b486a054b093b083a690a490964086baa6b890b7b364a054b093b083a690a490964086baa6b8b4a890b7b364a054b083a690a490964086baa6b8b4a890b7b364a054b083a690a49086baa6b8b4a890b7b364a054b083a690a49086baa6b8b4a8b364a054a49086baa6b8b4a8a054a49086ba90b7a054b083a690a490b3a5a054b573a49090b7a054b083a490964090b7b3a5a054b083b5739041a49091b790b7b087b3a5b175b573735175207120))).map Grid.toRows)
private def box21109_8_gram5_run0 : Option (Grid 12) := box21109_8_gram5_run0Rows.map Grid.ofRows
private theorem box21109_8_gram5_run0_eq : (box21109_8_gram4_left.bind (run row21109Orientation.signs 32 0x86baa6b8b4a890b7b486a054b093b083a690a490964086baa6b890b7b364a054b093b083a690a490964086baa6b8b4a890b7b364a054b083a690a490964086baa6b8b4a890b7b364a054b083a690a49086baa6b8b4a890b7b364a054b083a690a49086baa6b8b4a8b364a054a49086baa6b8b4a8a054a49086ba90b7a054b083a690a490b3a5a054b573a49090b7a054b083a490964090b7b3a5a054b083b5739041a49091b790b7b087b3a5b175b573735175207120)) = box21109_8_gram5_run0 := by decide +kernel

private def box21109_8_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_8_gram5_run0.bind (run row21109Orientation.signs 32 0x86baa6b8b4a890b7b486a054b093b083a690a490964086baa6b890b7b364a054b093b083a690a490964086baa6b8b4a890b7b364a054b083a690a490964086baa6b8b4a890b7b364a054b083a690a49086baa6b8b4a890b7b364a054b083a690a49086baa6b8b4a8b364a054a49086baa6b8b4a8a054))).map Grid.toRows)
private def box21109_8_gram5_run32 : Option (Grid 12) := box21109_8_gram5_run32Rows.map Grid.ofRows
private theorem box21109_8_gram5_run32_eq : (box21109_8_gram5_run0.bind (run row21109Orientation.signs 32 0x86baa6b8b4a890b7b486a054b093b083a690a490964086baa6b890b7b364a054b093b083a690a490964086baa6b8b4a890b7b364a054b083a690a490964086baa6b8b4a890b7b364a054b083a690a49086baa6b8b4a890b7b364a054b083a690a49086baa6b8b4a8b364a054a49086baa6b8b4a8a054)) = box21109_8_gram5_run32 := by decide +kernel

private def box21109_8_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_8_gram5_run32.bind (run row21109Orientation.signs 27 0x86baa6b8b4a890b7b486a054b093b083a690a490964086baa6b890b7b364a054b093b083a690a490964086baa6b8b4a890b7b364a054))).map Grid.toRows)
private def box21109_8_gram5_run64 : Option (Grid 12) := box21109_8_gram5_run64Rows.map Grid.ofRows
private theorem box21109_8_gram5_run64_eq : (box21109_8_gram5_run32.bind (run row21109Orientation.signs 27 0x86baa6b8b4a890b7b486a054b093b083a690a490964086baa6b890b7b364a054b093b083a690a490964086baa6b8b4a890b7b364a054)) = box21109_8_gram5_run64 := by decide +kernel

private theorem box21109_8_gram5_run : box21109_8_gram4_left.bind (run row21109Orientation.signs 91 0x86baa6b8b4a890b7b486a054b093b083a690a490964086baa6b890b7b364a054b093b083a690a490964086baa6b8b4a890b7b364a054b083a690a490964086baa6b8b4a890b7b364a054b083a690a49086baa6b8b4a890b7b364a054b083a690a49086baa6b8b4a8b364a054a49086baa6b8b4a8a054a49086ba90b7a054b083a690a490b3a5a054b573a49090b7a054b083a490964090b7b3a5a054b083b5739041a49091b790b7b087b3a5b175b573735175207120) = box21109_8_gram5_run64 :=
  run_from_eq row21109Orientation.signs 32 59 0x86baa6b8b4a890b7b486a054b093b083a690a490964086baa6b890b7b364a054b093b083a690a490964086baa6b8b4a890b7b364a054b083a690a490964086baa6b8b4a890b7b364a054b083a690a49086baa6b8b4a890b7b364a054b083a690a49086baa6b8b4a8b364a054a49086baa6b8b4a8a054a49086ba90b7a054b083a690a490b3a5a054b573a49090b7a054b083a490964090b7b3a5a054b083b5739041a49091b790b7b087b3a5b175b573735175207120 box21109_8_gram5_run0_eq (run_from_eq row21109Orientation.signs 32 27 0x86baa6b8b4a890b7b486a054b093b083a690a490964086baa6b890b7b364a054b093b083a690a490964086baa6b8b4a890b7b364a054b083a690a490964086baa6b8b4a890b7b364a054b083a690a49086baa6b8b4a890b7b364a054b083a690a49086baa6b8b4a8b364a054a49086baa6b8b4a8a054 box21109_8_gram5_run32_eq (box21109_8_gram5_run64_eq))

private def box21109_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_8_gram5_run64 0 0 1 2 (69939485011014) false).map Grid.toRows)
private def box21109_8_gram5_left : Option (Grid 12) := box21109_8_gram5_leftRows.map Grid.ofRows
private theorem box21109_8_gram5_left_eq : splitChild? row21109Orientation.signs box21109_8_gram5_run64 0 0 1 2 (69939485011014) false = box21109_8_gram5_left := by decide +kernel

private def box21109_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_8_gram5_run64 0 0 1 2 (69939485011014) true).map Grid.toRows)
private def box21109_8_gram5_right : Option (Grid 12) := box21109_8_gram5_rightRows.map Grid.ofRows
private theorem box21109_8_gram5_right_eq : splitChild? row21109Orientation.signs box21109_8_gram5_run64 0 0 1 2 (69939485011014) true = box21109_8_gram5_right := by decide +kernel

private def box21109_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_8_gram5_left.bind (run row21109Orientation.signs 2 0x31203251))).map Grid.toRows)
private def box21109_8_gram6_run0 : Option (Grid 12) := box21109_8_gram6_run0Rows.map Grid.ofRows
private theorem box21109_8_gram6_run0_eq : (box21109_8_gram5_left.bind (run row21109Orientation.signs 2 0x31203251)) = box21109_8_gram6_run0 := by decide +kernel

private theorem box21109_8_gram6_run : box21109_8_gram5_left.bind (run row21109Orientation.signs 2 0x31203251) = box21109_8_gram6_run0 :=
  box21109_8_gram6_run0_eq

def box21109_8_gram6 : Tree 12 := .close 2 0x31203251
private theorem box21109_8_gram6_checked : box21109_8_gram6.checkToFrom row21109Orientation.signs (fun _ => false) box21109_8_gram5_left = true :=
  Tree.checkToFrom_close_eq box21109_8_gram6_run (by decide +kernel)

private def box21109_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_8_gram5_right.bind (run row21109Orientation.signs 32 0x84628261614086baa6b8817560527532813286216521a6909640614086baa6b890b773858175b0848064a054b073845382536543605285327532827154316521732153215021a690a4909640712042103210))).map Grid.toRows)
private def box21109_8_gram7_run0 : Option (Grid 12) := box21109_8_gram7_run0Rows.map Grid.ofRows
private theorem box21109_8_gram7_run0_eq : (box21109_8_gram5_right.bind (run row21109Orientation.signs 32 0x84628261614086baa6b8817560527532813286216521a6909640614086baa6b890b773858175b0848064a054b073845382536543605285327532827154316521732153215021a690a4909640712042103210)) = box21109_8_gram7_run0 := by decide +kernel

private def box21109_8_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_8_gram7_run0.bind (run row21109Orientation.signs 9 0x84628261614086baa6b88175605275328132))).map Grid.toRows)
private def box21109_8_gram7_run32 : Option (Grid 12) := box21109_8_gram7_run32Rows.map Grid.ofRows
private theorem box21109_8_gram7_run32_eq : (box21109_8_gram7_run0.bind (run row21109Orientation.signs 9 0x84628261614086baa6b88175605275328132)) = box21109_8_gram7_run32 := by decide +kernel

private theorem box21109_8_gram7_run : box21109_8_gram5_right.bind (run row21109Orientation.signs 41 0x84628261614086baa6b8817560527532813286216521a6909640614086baa6b890b773858175b0848064a054b073845382536543605285327532827154316521732153215021a690a4909640712042103210) = box21109_8_gram7_run32 :=
  run_from_eq row21109Orientation.signs 32 9 0x84628261614086baa6b8817560527532813286216521a6909640614086baa6b890b773858175b0848064a054b073845382536543605285327532827154316521732153215021a690a4909640712042103210 box21109_8_gram7_run0_eq (box21109_8_gram7_run32_eq)

def box21109_8_gram7 : Tree 12 := .close 41 0x84628261614086baa6b8817560527532813286216521a6909640614086baa6b890b773858175b0848064a054b073845382536543605285327532827154316521732153215021a690a4909640712042103210
private theorem box21109_8_gram7_checked : box21109_8_gram7.checkToFrom row21109Orientation.signs (fun _ => false) box21109_8_gram5_right = true :=
  Tree.checkToFrom_close_eq box21109_8_gram7_run (by decide +kernel)

def box21109_8_gram5 : Tree 12 := .split 91 0x86baa6b8b4a890b7b486a054b093b083a690a490964086baa6b890b7b364a054b093b083a690a490964086baa6b8b4a890b7b364a054b083a690a490964086baa6b8b4a890b7b364a054b083a690a49086baa6b8b4a890b7b364a054b083a690a49086baa6b8b4a8b364a054a49086baa6b8b4a8a054a49086ba90b7a054b083a690a490b3a5a054b573a49090b7a054b083a490964090b7b3a5a054b083b5739041a49091b790b7b087b3a5b175b573735175207120 1 2 (69939485011014) box21109_8_gram6 box21109_8_gram7
private theorem box21109_8_gram5_checked : box21109_8_gram5.checkToFrom row21109Orientation.signs (fun _ => false) box21109_8_gram4_left = true :=
  Tree.checkToFrom_split_eq box21109_8_gram5_run box21109_8_gram5_left_eq box21109_8_gram5_right_eq box21109_8_gram6_checked box21109_8_gram7_checked

private theorem box21109_8_gram8_run : box21109_8_gram4_right.bind (run row21109Orientation.signs 0 0x0) = box21109_8_gram4_right :=
  run_from_zero row21109Orientation.signs 0 box21109_8_gram4_right

private def box21109_8_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_8_gram4_right 0 0 1 2 (69939485011014) false).map Grid.toRows)
private def box21109_8_gram8_left : Option (Grid 12) := box21109_8_gram8_leftRows.map Grid.ofRows
private theorem box21109_8_gram8_left_eq : splitChild? row21109Orientation.signs box21109_8_gram4_right 0 0 1 2 (69939485011014) false = box21109_8_gram8_left := by decide +kernel

private def box21109_8_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_8_gram4_right 0 0 1 2 (69939485011014) true).map Grid.toRows)
private def box21109_8_gram8_right : Option (Grid 12) := box21109_8_gram8_rightRows.map Grid.ofRows
private theorem box21109_8_gram8_right_eq : splitChild? row21109Orientation.signs box21109_8_gram4_right 0 0 1 2 (69939485011014) true = box21109_8_gram8_right := by decide +kernel

private def box21109_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_8_gram8_left.bind (run row21109Orientation.signs 2 0x31203251))).map Grid.toRows)
private def box21109_8_gram9_run0 : Option (Grid 12) := box21109_8_gram9_run0Rows.map Grid.ofRows
private theorem box21109_8_gram9_run0_eq : (box21109_8_gram8_left.bind (run row21109Orientation.signs 2 0x31203251)) = box21109_8_gram9_run0 := by decide +kernel

private theorem box21109_8_gram9_run : box21109_8_gram8_left.bind (run row21109Orientation.signs 2 0x31203251) = box21109_8_gram9_run0 :=
  box21109_8_gram9_run0_eq

def box21109_8_gram9 : Tree 12 := .close 2 0x31203251
private theorem box21109_8_gram9_checked : box21109_8_gram9.checkToFrom row21109Orientation.signs (fun _ => false) box21109_8_gram8_left = true :=
  Tree.checkToFrom_close_eq box21109_8_gram9_run (by decide +kernel)

private def box21109_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_8_gram8_right.bind (run row21109Orientation.signs 32 0x907665436052762165219640634061409076654360527621652196406340614090766543605276216521964063406140907665436052762165219640634061409076654360527621652196406340614090767385654360527621652196406340614090b7a054b0836543804360529041652163406140541091b7b3a5b1a5b57384538253654360527532a432a1326521732153215021712042103210))).map Grid.toRows)
private def box21109_8_gram10_run0 : Option (Grid 12) := box21109_8_gram10_run0Rows.map Grid.ofRows
private theorem box21109_8_gram10_run0_eq : (box21109_8_gram8_right.bind (run row21109Orientation.signs 32 0x907665436052762165219640634061409076654360527621652196406340614090766543605276216521964063406140907665436052762165219640634061409076654360527621652196406340614090767385654360527621652196406340614090b7a054b0836543804360529041652163406140541091b7b3a5b1a5b57384538253654360527532a432a1326521732153215021712042103210)) = box21109_8_gram10_run0 := by decide +kernel

private def box21109_8_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_8_gram10_run0.bind (run row21109Orientation.signs 32 0x9076654360527621652196406340614090766543605276216521964063406140907665436052762165219640634061409076654360527621652196406340614090766543605276216521964063406140907673856543605276216521))).map Grid.toRows)
private def box21109_8_gram10_run32 : Option (Grid 12) := box21109_8_gram10_run32Rows.map Grid.ofRows
private theorem box21109_8_gram10_run32_eq : (box21109_8_gram10_run0.bind (run row21109Orientation.signs 32 0x9076654360527621652196406340614090766543605276216521964063406140907665436052762165219640634061409076654360527621652196406340614090766543605276216521964063406140907673856543605276216521)) = box21109_8_gram10_run32 := by decide +kernel

private def box21109_8_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_8_gram10_run32.bind (run row21109Orientation.signs 14 0x90766543605276216521964063406140907665436052762165219640))).map Grid.toRows)
private def box21109_8_gram10_run64 : Option (Grid 12) := box21109_8_gram10_run64Rows.map Grid.ofRows
private theorem box21109_8_gram10_run64_eq : (box21109_8_gram10_run32.bind (run row21109Orientation.signs 14 0x90766543605276216521964063406140907665436052762165219640)) = box21109_8_gram10_run64 := by decide +kernel

private theorem box21109_8_gram10_run : box21109_8_gram8_right.bind (run row21109Orientation.signs 78 0x907665436052762165219640634061409076654360527621652196406340614090766543605276216521964063406140907665436052762165219640634061409076654360527621652196406340614090767385654360527621652196406340614090b7a054b0836543804360529041652163406140541091b7b3a5b1a5b57384538253654360527532a432a1326521732153215021712042103210) = box21109_8_gram10_run64 :=
  run_from_eq row21109Orientation.signs 32 46 0x907665436052762165219640634061409076654360527621652196406340614090766543605276216521964063406140907665436052762165219640634061409076654360527621652196406340614090767385654360527621652196406340614090b7a054b0836543804360529041652163406140541091b7b3a5b1a5b57384538253654360527532a432a1326521732153215021712042103210 box21109_8_gram10_run0_eq (run_from_eq row21109Orientation.signs 32 14 0x9076654360527621652196406340614090766543605276216521964063406140907665436052762165219640634061409076654360527621652196406340614090766543605276216521964063406140907673856543605276216521 box21109_8_gram10_run32_eq (box21109_8_gram10_run64_eq))

private def box21109_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_8_gram10_run64 0 0 0 7 (167526128483814) false).map Grid.toRows)
private def box21109_8_gram10_left : Option (Grid 12) := box21109_8_gram10_leftRows.map Grid.ofRows
private theorem box21109_8_gram10_left_eq : splitChild? row21109Orientation.signs box21109_8_gram10_run64 0 0 0 7 (167526128483814) false = box21109_8_gram10_left := by decide +kernel

private def box21109_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21109Orientation.signs box21109_8_gram10_run64 0 0 0 7 (167526128483814) true).map Grid.toRows)
private def box21109_8_gram10_right : Option (Grid 12) := box21109_8_gram10_rightRows.map Grid.ofRows
private theorem box21109_8_gram10_right_eq : splitChild? row21109Orientation.signs box21109_8_gram10_run64 0 0 0 7 (167526128483814) true = box21109_8_gram10_right := by decide +kernel

private def box21109_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_8_gram10_left.bind (run row21109Orientation.signs 32 0xa8b6a690964086baa6b890b7b096a054b083b073b3a2b261a690a490964086baa6b89076b1a5a054b283b083b573b1738621a690a4909640b7a89076b3a5b175a793b573a7328671827176217321964075207120))).map Grid.toRows)
private def box21109_8_gram11_run0 : Option (Grid 12) := box21109_8_gram11_run0Rows.map Grid.ofRows
private theorem box21109_8_gram11_run0_eq : (box21109_8_gram10_left.bind (run row21109Orientation.signs 32 0xa8b6a690964086baa6b890b7b096a054b083b073b3a2b261a690a490964086baa6b89076b1a5a054b283b083b573b1738621a690a4909640b7a89076b3a5b175a793b573a7328671827176217321964075207120)) = box21109_8_gram11_run0 := by decide +kernel

private def box21109_8_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_8_gram11_run0.bind (run row21109Orientation.signs 10 0xa8b6a690964086baa6b890b7b096a054b083b073))).map Grid.toRows)
private def box21109_8_gram11_run32 : Option (Grid 12) := box21109_8_gram11_run32Rows.map Grid.ofRows
private theorem box21109_8_gram11_run32_eq : (box21109_8_gram11_run0.bind (run row21109Orientation.signs 10 0xa8b6a690964086baa6b890b7b096a054b083b073)) = box21109_8_gram11_run32 := by decide +kernel

private theorem box21109_8_gram11_run : box21109_8_gram10_left.bind (run row21109Orientation.signs 42 0xa8b6a690964086baa6b890b7b096a054b083b073b3a2b261a690a490964086baa6b89076b1a5a054b283b083b573b1738621a690a4909640b7a89076b3a5b175a793b573a7328671827176217321964075207120) = box21109_8_gram11_run32 :=
  run_from_eq row21109Orientation.signs 32 10 0xa8b6a690964086baa6b890b7b096a054b083b073b3a2b261a690a490964086baa6b89076b1a5a054b283b083b573b1738621a690a4909640b7a89076b3a5b175a793b573a7328671827176217321964075207120 box21109_8_gram11_run0_eq (box21109_8_gram11_run32_eq)

def box21109_8_gram11 : Tree 12 := .close 42 0xa8b6a690964086baa6b890b7b096a054b083b073b3a2b261a690a490964086baa6b89076b1a5a054b283b083b573b1738621a690a4909640b7a89076b3a5b175a793b573a7328671827176217321964075207120
private theorem box21109_8_gram11_checked : box21109_8_gram11.checkToFrom row21109Orientation.signs (fun _ => false) box21109_8_gram10_left = true :=
  Tree.checkToFrom_close_eq box21109_8_gram11_run (by decide +kernel)

private def box21109_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_8_gram10_right.bind (run row21109Orientation.signs 32 0x906460727681762196a086406140813086baa6b89076a0848064a05484536072853276818671826196a0a690a490a460964086baa6b89076a0547681a690a490964086baa6b89076a054605286717621a690a4909640614086baa6b89076a0546543a690a4909640634086baa6b89076a0546052867176216521a690a49096406140907665436052762165219640634061407120))).map Grid.toRows)
private def box21109_8_gram12_run0 : Option (Grid 12) := box21109_8_gram12_run0Rows.map Grid.ofRows
private theorem box21109_8_gram12_run0_eq : (box21109_8_gram10_right.bind (run row21109Orientation.signs 32 0x906460727681762196a086406140813086baa6b89076a0848064a05484536072853276818671826196a0a690a490a460964086baa6b89076a0547681a690a490964086baa6b89076a054605286717621a690a4909640614086baa6b89076a0546543a690a4909640634086baa6b89076a0546052867176216521a690a49096406140907665436052762165219640634061407120)) = box21109_8_gram12_run0 := by decide +kernel

private def box21109_8_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_8_gram12_run0.bind (run row21109Orientation.signs 32 0x906460727681762196a086406140813086baa6b89076a0848064a05484536072853276818671826196a0a690a490a460964086baa6b89076a0547681a690a490964086baa6b89076a054605286717621a690a490))).map Grid.toRows)
private def box21109_8_gram12_run32 : Option (Grid 12) := box21109_8_gram12_run32Rows.map Grid.ofRows
private theorem box21109_8_gram12_run32_eq : (box21109_8_gram12_run0.bind (run row21109Orientation.signs 32 0x906460727681762196a086406140813086baa6b89076a0848064a05484536072853276818671826196a0a690a490a460964086baa6b89076a0547681a690a490964086baa6b89076a054605286717621a690a490)) = box21109_8_gram12_run32 := by decide +kernel

private def box21109_8_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21109_8_gram12_run32.bind (run row21109Orientation.signs 10 0x906460727681762196a086406140813086baa6b8))).map Grid.toRows)
private def box21109_8_gram12_run64 : Option (Grid 12) := box21109_8_gram12_run64Rows.map Grid.ofRows
private theorem box21109_8_gram12_run64_eq : (box21109_8_gram12_run32.bind (run row21109Orientation.signs 10 0x906460727681762196a086406140813086baa6b8)) = box21109_8_gram12_run64 := by decide +kernel

private theorem box21109_8_gram12_run : box21109_8_gram10_right.bind (run row21109Orientation.signs 74 0x906460727681762196a086406140813086baa6b89076a0848064a05484536072853276818671826196a0a690a490a460964086baa6b89076a0547681a690a490964086baa6b89076a054605286717621a690a4909640614086baa6b89076a0546543a690a4909640634086baa6b89076a0546052867176216521a690a49096406140907665436052762165219640634061407120) = box21109_8_gram12_run64 :=
  run_from_eq row21109Orientation.signs 32 42 0x906460727681762196a086406140813086baa6b89076a0848064a05484536072853276818671826196a0a690a490a460964086baa6b89076a0547681a690a490964086baa6b89076a054605286717621a690a4909640614086baa6b89076a0546543a690a4909640634086baa6b89076a0546052867176216521a690a49096406140907665436052762165219640634061407120 box21109_8_gram12_run0_eq (run_from_eq row21109Orientation.signs 32 10 0x906460727681762196a086406140813086baa6b89076a0848064a05484536072853276818671826196a0a690a490a460964086baa6b89076a0547681a690a490964086baa6b89076a054605286717621a690a490 box21109_8_gram12_run32_eq (box21109_8_gram12_run64_eq))

def box21109_8_gram12 : Tree 12 := .close 74 0x906460727681762196a086406140813086baa6b89076a0848064a05484536072853276818671826196a0a690a490a460964086baa6b89076a0547681a690a490964086baa6b89076a054605286717621a690a4909640614086baa6b89076a0546543a690a4909640634086baa6b89076a0546052867176216521a690a49096406140907665436052762165219640634061407120
private theorem box21109_8_gram12_checked : box21109_8_gram12.checkToFrom row21109Orientation.signs (fun _ => false) box21109_8_gram10_right = true :=
  Tree.checkToFrom_close_eq box21109_8_gram12_run (by decide +kernel)

def box21109_8_gram10 : Tree 12 := .split 78 0x907665436052762165219640634061409076654360527621652196406340614090766543605276216521964063406140907665436052762165219640634061409076654360527621652196406340614090767385654360527621652196406340614090b7a054b0836543804360529041652163406140541091b7b3a5b1a5b57384538253654360527532a432a1326521732153215021712042103210 0 7 (167526128483814) box21109_8_gram11 box21109_8_gram12
private theorem box21109_8_gram10_checked : box21109_8_gram10.checkToFrom row21109Orientation.signs (fun _ => false) box21109_8_gram8_right = true :=
  Tree.checkToFrom_split_eq box21109_8_gram10_run box21109_8_gram10_left_eq box21109_8_gram10_right_eq box21109_8_gram11_checked box21109_8_gram12_checked

def box21109_8_gram8 : Tree 12 := .split 0 0x0 1 2 (69939485011014) box21109_8_gram9 box21109_8_gram10
private theorem box21109_8_gram8_checked : box21109_8_gram8.checkToFrom row21109Orientation.signs (fun _ => false) box21109_8_gram4_right = true :=
  Tree.checkToFrom_split_eq box21109_8_gram8_run box21109_8_gram8_left_eq box21109_8_gram8_right_eq box21109_8_gram9_checked box21109_8_gram10_checked

def box21109_8_gram4 : Tree 12 := .split 13 0x864063406052614065436340605265436340605265436340b083 0 7 (159387131376236) box21109_8_gram5 box21109_8_gram8
theorem box21109_8_gram4_checked : box21109_8_gram4.checkToFrom row21109Orientation.signs (fun _ => false) box21109_8_gram3_left = true :=
  Tree.checkToFrom_split_eq box21109_8_gram4_run box21109_8_gram4_left_eq box21109_8_gram4_right_eq box21109_8_gram5_checked box21109_8_gram8_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
