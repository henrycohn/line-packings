module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box17.Bounds

/-! # Gram checks for row 27686 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_17_gram796_run : box27686_17_gram795_left.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram795_left :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram795_left

private def box27686_17_gram796_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram795_left 0 0 1 7 (-45816331701843) false).map Grid.toRows)
private def box27686_17_gram796_left : Option (Grid 12) := box27686_17_gram796_leftRows.map Grid.ofRows
private theorem box27686_17_gram796_left_eq : splitChild? row27686Orientation.signs box27686_17_gram795_left 0 0 1 7 (-45816331701843) false = box27686_17_gram796_left := by decide +kernel

private def box27686_17_gram796_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram795_left 0 0 1 7 (-45816331701843) true).map Grid.toRows)
private def box27686_17_gram796_right : Option (Grid 12) := box27686_17_gram796_rightRows.map Grid.ofRows
private theorem box27686_17_gram796_right_eq : splitChild? row27686Orientation.signs box27686_17_gram795_left 0 0 1 7 (-45816331701843) true = box27686_17_gram796_right := by decide +kernel

private def box27686_17_gram797_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram796_left.bind (run row27686Orientation.signs 22 0x87317194819397839183817387a1987197319174819397839173987197319180917497839830807387a17031))).map Grid.toRows)
private def box27686_17_gram797_run0 : Option (Grid 12) := box27686_17_gram797_run0Rows.map Grid.ofRows
private theorem box27686_17_gram797_run0_eq : (box27686_17_gram796_left.bind (run row27686Orientation.signs 22 0x87317194819397839183817387a1987197319174819397839173987197319180917497839830807387a17031)) = box27686_17_gram797_run0 := by decide +kernel

private theorem box27686_17_gram797_run : box27686_17_gram796_left.bind (run row27686Orientation.signs 22 0x87317194819397839183817387a1987197319174819397839173987197319180917497839830807387a17031) = box27686_17_gram797_run0 :=
  box27686_17_gram797_run0_eq

def box27686_17_gram797 : Tree 12 := .close 22 0x87317194819397839183817387a1987197319174819397839173987197319180917497839830807387a17031
private theorem box27686_17_gram797_checked : box27686_17_gram797.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram796_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram797_run (by decide +kernel)

private def box27686_17_gram798_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram796_right.bind (run row27686Orientation.signs 3 0x923032707031))).map Grid.toRows)
private def box27686_17_gram798_run0 : Option (Grid 12) := box27686_17_gram798_run0Rows.map Grid.ofRows
private theorem box27686_17_gram798_run0_eq : (box27686_17_gram796_right.bind (run row27686Orientation.signs 3 0x923032707031)) = box27686_17_gram798_run0 := by decide +kernel

private theorem box27686_17_gram798_run : box27686_17_gram796_right.bind (run row27686Orientation.signs 3 0x923032707031) = box27686_17_gram798_run0 :=
  box27686_17_gram798_run0_eq

private def box27686_17_gram798_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram798_run0 0 0 1 10 (45816331701842) false).map Grid.toRows)
private def box27686_17_gram798_left : Option (Grid 12) := box27686_17_gram798_leftRows.map Grid.ofRows
private theorem box27686_17_gram798_left_eq : splitChild? row27686Orientation.signs box27686_17_gram798_run0 0 0 1 10 (45816331701842) false = box27686_17_gram798_left := by decide +kernel

private def box27686_17_gram798_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram798_run0 0 0 1 10 (45816331701842) true).map Grid.toRows)
private def box27686_17_gram798_right : Option (Grid 12) := box27686_17_gram798_rightRows.map Grid.ofRows
private theorem box27686_17_gram798_right_eq : splitChild? row27686Orientation.signs box27686_17_gram798_run0 0 0 1 10 (45816331701842) true = box27686_17_gram798_right := by decide +kernel

private def box27686_17_gram799_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram798_left.bind (run row27686Orientation.signs 4 0x84a787a175a1a471))).map Grid.toRows)
private def box27686_17_gram799_run0 : Option (Grid 12) := box27686_17_gram799_run0Rows.map Grid.ofRows
private theorem box27686_17_gram799_run0_eq : (box27686_17_gram798_left.bind (run row27686Orientation.signs 4 0x84a787a175a1a471)) = box27686_17_gram799_run0 := by decide +kernel

private theorem box27686_17_gram799_run : box27686_17_gram798_left.bind (run row27686Orientation.signs 4 0x84a787a175a1a471) = box27686_17_gram799_run0 :=
  box27686_17_gram799_run0_eq

private def box27686_17_gram799_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram799_run0 0 0 3 7 (75957669076354) false).map Grid.toRows)
private def box27686_17_gram799_left : Option (Grid 12) := box27686_17_gram799_leftRows.map Grid.ofRows
private theorem box27686_17_gram799_left_eq : splitChild? row27686Orientation.signs box27686_17_gram799_run0 0 0 3 7 (75957669076354) false = box27686_17_gram799_left := by decide +kernel

private def box27686_17_gram799_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram799_run0 0 0 3 7 (75957669076354) true).map Grid.toRows)
private def box27686_17_gram799_right : Option (Grid 12) := box27686_17_gram799_rightRows.map Grid.ofRows
private theorem box27686_17_gram799_right_eq : splitChild? row27686Orientation.signs box27686_17_gram799_run0 0 0 3 7 (75957669076354) true = box27686_17_gram799_right := by decide +kernel

private def box27686_17_gram800_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram799_left.bind (run row27686Orientation.signs 15 0x978398302130321081732173807363722130321021303210217376536372))).map Grid.toRows)
private def box27686_17_gram800_run0 : Option (Grid 12) := box27686_17_gram800_run0Rows.map Grid.ofRows
private theorem box27686_17_gram800_run0_eq : (box27686_17_gram799_left.bind (run row27686Orientation.signs 15 0x978398302130321081732173807363722130321021303210217376536372)) = box27686_17_gram800_run0 := by decide +kernel

private theorem box27686_17_gram800_run : box27686_17_gram799_left.bind (run row27686Orientation.signs 15 0x978398302130321081732173807363722130321021303210217376536372) = box27686_17_gram800_run0 :=
  box27686_17_gram800_run0_eq

private def box27686_17_gram800_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram800_run0 0 0 1 7 (-34295154944767) false).map Grid.toRows)
private def box27686_17_gram800_left : Option (Grid 12) := box27686_17_gram800_leftRows.map Grid.ofRows
private theorem box27686_17_gram800_left_eq : splitChild? row27686Orientation.signs box27686_17_gram800_run0 0 0 1 7 (-34295154944767) false = box27686_17_gram800_left := by decide +kernel

private def box27686_17_gram800_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram800_run0 0 0 1 7 (-34295154944767) true).map Grid.toRows)
private def box27686_17_gram800_right : Option (Grid 12) := box27686_17_gram800_rightRows.map Grid.ofRows
private theorem box27686_17_gram800_right_eq : splitChild? row27686Orientation.signs box27686_17_gram800_run0 0 0 1 7 (-34295154944767) true = box27686_17_gram800_right := by decide +kernel

private def box27686_17_gram801_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram800_left.bind (run row27686Orientation.signs 14 0x918481939183847184909180981091748173807387a184a1a4717031))).map Grid.toRows)
private def box27686_17_gram801_run0 : Option (Grid 12) := box27686_17_gram801_run0Rows.map Grid.ofRows
private theorem box27686_17_gram801_run0_eq : (box27686_17_gram800_left.bind (run row27686Orientation.signs 14 0x918481939183847184909180981091748173807387a184a1a4717031)) = box27686_17_gram801_run0 := by decide +kernel

private theorem box27686_17_gram801_run : box27686_17_gram800_left.bind (run row27686Orientation.signs 14 0x918481939183847184909180981091748173807387a184a1a4717031) = box27686_17_gram801_run0 :=
  box27686_17_gram801_run0_eq

def box27686_17_gram801 : Tree 12 := .close 14 0x918481939183847184909180981091748173807387a184a1a4717031
private theorem box27686_17_gram801_checked : box27686_17_gram801.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram800_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram801_run (by decide +kernel)

private def box27686_17_gram802_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram800_right.bind (run row27686Orientation.signs 32 0x92b898b692b682b6b286b2858673827396536372763253212180321096b86387218782b6b5865286b2769574978386739573857363727632b781854184909840213032106387b18497836372763287a184a14081849098402130321063a88273527381738073637287a184a14081a671864021303210618764a5b783b18381738073a65376536372607287a184a154718490983021303210b3a884a7817321738073765387a175a1a471a3715371407175417031))).map Grid.toRows)
private def box27686_17_gram802_run0 : Option (Grid 12) := box27686_17_gram802_run0Rows.map Grid.ofRows
private theorem box27686_17_gram802_run0_eq : (box27686_17_gram800_right.bind (run row27686Orientation.signs 32 0x92b898b692b682b6b286b2858673827396536372763253212180321096b86387218782b6b5865286b2769574978386739573857363727632b781854184909840213032106387b18497836372763287a184a14081849098402130321063a88273527381738073637287a184a14081a671864021303210618764a5b783b18381738073a65376536372607287a184a154718490983021303210b3a884a7817321738073765387a175a1a471a3715371407175417031)) = box27686_17_gram802_run0 := by decide +kernel

private def box27686_17_gram802_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram802_run0.bind (run row27686Orientation.signs 32 0x92b898b692b682b6b286b2858673827396536372763253212180321096b86387218782b6b5865286b2769574978386739573857363727632b781854184909840213032106387b18497836372763287a184a14081849098402130321063a88273527381738073637287a184a14081a67186402130))).map Grid.toRows)
private def box27686_17_gram802_run32 : Option (Grid 12) := box27686_17_gram802_run32Rows.map Grid.ofRows
private theorem box27686_17_gram802_run32_eq : (box27686_17_gram802_run0.bind (run row27686Orientation.signs 32 0x92b898b692b682b6b286b2858673827396536372763253212180321096b86387218782b6b5865286b2769574978386739573857363727632b781854184909840213032106387b18497836372763287a184a14081849098402130321063a88273527381738073637287a184a14081a67186402130)) = box27686_17_gram802_run32 := by decide +kernel

private def box27686_17_gram802_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram802_run32.bind (run row27686Orientation.signs 26 0x92b898b692b682b6b286b2858673827396536372763253212180321096b86387218782b6b5865286b27695749783867395738573))).map Grid.toRows)
private def box27686_17_gram802_run64 : Option (Grid 12) := box27686_17_gram802_run64Rows.map Grid.ofRows
private theorem box27686_17_gram802_run64_eq : (box27686_17_gram802_run32.bind (run row27686Orientation.signs 26 0x92b898b692b682b6b286b2858673827396536372763253212180321096b86387218782b6b5865286b27695749783867395738573)) = box27686_17_gram802_run64 := by decide +kernel

private theorem box27686_17_gram802_run : box27686_17_gram800_right.bind (run row27686Orientation.signs 90 0x92b898b692b682b6b286b2858673827396536372763253212180321096b86387218782b6b5865286b2769574978386739573857363727632b781854184909840213032106387b18497836372763287a184a14081849098402130321063a88273527381738073637287a184a14081a671864021303210618764a5b783b18381738073a65376536372607287a184a154718490983021303210b3a884a7817321738073765387a175a1a471a3715371407175417031) = box27686_17_gram802_run64 :=
  run_from_eq row27686Orientation.signs 32 58 0x92b898b692b682b6b286b2858673827396536372763253212180321096b86387218782b6b5865286b2769574978386739573857363727632b781854184909840213032106387b18497836372763287a184a14081849098402130321063a88273527381738073637287a184a14081a671864021303210618764a5b783b18381738073a65376536372607287a184a154718490983021303210b3a884a7817321738073765387a175a1a471a3715371407175417031 box27686_17_gram802_run0_eq (run_from_eq row27686Orientation.signs 32 26 0x92b898b692b682b6b286b2858673827396536372763253212180321096b86387218782b6b5865286b2769574978386739573857363727632b781854184909840213032106387b18497836372763287a184a14081849098402130321063a88273527381738073637287a184a14081a67186402130 box27686_17_gram802_run32_eq (box27686_17_gram802_run64_eq))

def box27686_17_gram802 : Tree 12 := .close 90 0x92b898b692b682b6b286b2858673827396536372763253212180321096b86387218782b6b5865286b2769574978386739573857363727632b781854184909840213032106387b18497836372763287a184a14081849098402130321063a88273527381738073637287a184a14081a671864021303210618764a5b783b18381738073a65376536372607287a184a154718490983021303210b3a884a7817321738073765387a175a1a471a3715371407175417031
private theorem box27686_17_gram802_checked : box27686_17_gram802.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram800_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram802_run (by decide +kernel)

def box27686_17_gram800 : Tree 12 := .split 15 0x978398302130321081732173807363722130321021303210217376536372 1 7 (-34295154944767) box27686_17_gram801 box27686_17_gram802
private theorem box27686_17_gram800_checked : box27686_17_gram800.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram799_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram800_run box27686_17_gram800_left_eq box27686_17_gram800_right_eq box27686_17_gram801_checked box27686_17_gram802_checked

private def box27686_17_gram803_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram799_right.bind (run row27686Orientation.signs 4 0x9830807376536372))).map Grid.toRows)
private def box27686_17_gram803_run0 : Option (Grid 12) := box27686_17_gram803_run0Rows.map Grid.ofRows
private theorem box27686_17_gram803_run0_eq : (box27686_17_gram799_right.bind (run row27686Orientation.signs 4 0x9830807376536372)) = box27686_17_gram803_run0 := by decide +kernel

private theorem box27686_17_gram803_run : box27686_17_gram799_right.bind (run row27686Orientation.signs 4 0x9830807376536372) = box27686_17_gram803_run0 :=
  box27686_17_gram803_run0_eq

private def box27686_17_gram803_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram803_run0 0 0 1 7 (-34295154944767) false).map Grid.toRows)
private def box27686_17_gram803_left : Option (Grid 12) := box27686_17_gram803_leftRows.map Grid.ofRows
private theorem box27686_17_gram803_left_eq : splitChild? row27686Orientation.signs box27686_17_gram803_run0 0 0 1 7 (-34295154944767) false = box27686_17_gram803_left := by decide +kernel

private def box27686_17_gram803_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram803_run0 0 0 1 7 (-34295154944767) true).map Grid.toRows)
private def box27686_17_gram803_right : Option (Grid 12) := box27686_17_gram803_rightRows.map Grid.ofRows
private theorem box27686_17_gram803_right_eq : splitChild? row27686Orientation.signs box27686_17_gram803_run0 0 0 1 7 (-34295154944767) true = box27686_17_gram803_right := by decide +kernel

private def box27686_17_gram804_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram803_left.bind (run row27686Orientation.signs 15 0x987197417194917481939783918391809810917497838173807387a17031))).map Grid.toRows)
private def box27686_17_gram804_run0 : Option (Grid 12) := box27686_17_gram804_run0Rows.map Grid.ofRows
private theorem box27686_17_gram804_run0_eq : (box27686_17_gram803_left.bind (run row27686Orientation.signs 15 0x987197417194917481939783918391809810917497838173807387a17031)) = box27686_17_gram804_run0 := by decide +kernel

private theorem box27686_17_gram804_run : box27686_17_gram803_left.bind (run row27686Orientation.signs 15 0x987197417194917481939783918391809810917497838173807387a17031) = box27686_17_gram804_run0 :=
  box27686_17_gram804_run0_eq

def box27686_17_gram804 : Tree 12 := .close 15 0x987197417194917481939783918391809810917497838173807387a17031
private theorem box27686_17_gram804_checked : box27686_17_gram804.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram803_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram804_run (by decide +kernel)

private def box27686_17_gram805_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram803_right.bind (run row27686Orientation.signs 32 0x60877653637060877653637060877653637060877653637060877653637060877653637060877653849063709830608781738073765387a1637081732173765387a153717541327063203210b3a881732173607287a175a15471a37140717031))).map Grid.toRows)
private def box27686_17_gram805_run0 : Option (Grid 12) := box27686_17_gram805_run0Rows.map Grid.ofRows
private theorem box27686_17_gram805_run0_eq : (box27686_17_gram803_right.bind (run row27686Orientation.signs 32 0x60877653637060877653637060877653637060877653637060877653637060877653637060877653849063709830608781738073765387a1637081732173765387a153717541327063203210b3a881732173607287a175a15471a37140717031)) = box27686_17_gram805_run0 := by decide +kernel

private def box27686_17_gram805_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram805_run0.bind (run row27686Orientation.signs 16 0x6087765363706087765363706087765363706087765363706087765363706087))).map Grid.toRows)
private def box27686_17_gram805_run32 : Option (Grid 12) := box27686_17_gram805_run32Rows.map Grid.ofRows
private theorem box27686_17_gram805_run32_eq : (box27686_17_gram805_run0.bind (run row27686Orientation.signs 16 0x6087765363706087765363706087765363706087765363706087765363706087)) = box27686_17_gram805_run32 := by decide +kernel

private theorem box27686_17_gram805_run : box27686_17_gram803_right.bind (run row27686Orientation.signs 48 0x60877653637060877653637060877653637060877653637060877653637060877653637060877653849063709830608781738073765387a1637081732173765387a153717541327063203210b3a881732173607287a175a15471a37140717031) = box27686_17_gram805_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x60877653637060877653637060877653637060877653637060877653637060877653637060877653849063709830608781738073765387a1637081732173765387a153717541327063203210b3a881732173607287a175a15471a37140717031 box27686_17_gram805_run0_eq (box27686_17_gram805_run32_eq)

private def box27686_17_gram805_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram805_run32 0 0 1 10 (34295154944766) false).map Grid.toRows)
private def box27686_17_gram805_left : Option (Grid 12) := box27686_17_gram805_leftRows.map Grid.ofRows
private theorem box27686_17_gram805_left_eq : splitChild? row27686Orientation.signs box27686_17_gram805_run32 0 0 1 10 (34295154944766) false = box27686_17_gram805_left := by decide +kernel

private def box27686_17_gram805_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram805_run32 0 0 1 10 (34295154944766) true).map Grid.toRows)
private def box27686_17_gram805_right : Option (Grid 12) := box27686_17_gram805_rightRows.map Grid.ofRows
private theorem box27686_17_gram805_right_eq : splitChild? row27686Orientation.signs box27686_17_gram805_run32 0 0 1 10 (34295154944766) true = box27686_17_gram805_right := by decide +kernel

private def box27686_17_gram806_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram805_left.bind (run row27686Orientation.signs 32 0xb286b285b253864086b996b8b58664a5857382735273a65340815371754184906370984096408640608764a581738073a653765387a175a184a154a1a471a371a451))).map Grid.toRows)
private def box27686_17_gram806_run0 : Option (Grid 12) := box27686_17_gram806_run0Rows.map Grid.ofRows
private theorem box27686_17_gram806_run0_eq : (box27686_17_gram805_left.bind (run row27686Orientation.signs 32 0xb286b285b253864086b996b8b58664a5857382735273a65340815371754184906370984096408640608764a581738073a653765387a175a184a154a1a471a371a451)) = box27686_17_gram806_run0 := by decide +kernel

private def box27686_17_gram806_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram806_run0.bind (run row27686Orientation.signs 1 0xb286))).map Grid.toRows)
private def box27686_17_gram806_run32 : Option (Grid 12) := box27686_17_gram806_run32Rows.map Grid.ofRows
private theorem box27686_17_gram806_run32_eq : (box27686_17_gram806_run0.bind (run row27686Orientation.signs 1 0xb286)) = box27686_17_gram806_run32 := by decide +kernel

private theorem box27686_17_gram806_run : box27686_17_gram805_left.bind (run row27686Orientation.signs 33 0xb286b285b253864086b996b8b58664a5857382735273a65340815371754184906370984096408640608764a581738073a653765387a175a184a154a1a471a371a451) = box27686_17_gram806_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0xb286b285b253864086b996b8b58664a5857382735273a65340815371754184906370984096408640608764a581738073a653765387a175a184a154a1a471a371a451 box27686_17_gram806_run0_eq (box27686_17_gram806_run32_eq)

def box27686_17_gram806 : Tree 12 := .close 33 0xb286b285b253864086b996b8b58664a5857382735273a65340815371754184906370984096408640608764a581738073a653765387a175a184a154a1a471a371a451
private theorem box27686_17_gram806_checked : box27686_17_gram806.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram805_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram806_run (by decide +kernel)

private def box27686_17_gram807_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram805_right.bind (run row27686Orientation.signs 32 0x82b992b898b682b6b286b285827352639253984096408640321096b863872187608782b6528664a595749783a653b253763287a184a1408195418490649063709840864096b863a86087b586528664a5a685918385738273527381738073a653765387a185a184a1408185715471537184909180637098408640608764a581738073a653765387a175a184a154a1a471a3716370))).map Grid.toRows)
private def box27686_17_gram807_run0 : Option (Grid 12) := box27686_17_gram807_run0Rows.map Grid.ofRows
private theorem box27686_17_gram807_run0_eq : (box27686_17_gram805_right.bind (run row27686Orientation.signs 32 0x82b992b898b682b6b286b285827352639253984096408640321096b863872187608782b6528664a595749783a653b253763287a184a1408195418490649063709840864096b863a86087b586528664a5a685918385738273527381738073a653765387a185a184a1408185715471537184909180637098408640608764a581738073a653765387a175a184a154a1a471a3716370)) = box27686_17_gram807_run0 := by decide +kernel

private def box27686_17_gram807_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram807_run0.bind (run row27686Orientation.signs 32 0x82b992b898b682b6b286b285827352639253984096408640321096b863872187608782b6528664a595749783a653b253763287a184a1408195418490649063709840864096b863a86087b586528664a5a6859183))).map Grid.toRows)
private def box27686_17_gram807_run32 : Option (Grid 12) := box27686_17_gram807_run32Rows.map Grid.ofRows
private theorem box27686_17_gram807_run32_eq : (box27686_17_gram807_run0.bind (run row27686Orientation.signs 32 0x82b992b898b682b6b286b285827352639253984096408640321096b863872187608782b6528664a595749783a653b253763287a184a1408195418490649063709840864096b863a86087b586528664a5a6859183)) = box27686_17_gram807_run32 := by decide +kernel

private def box27686_17_gram807_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram807_run32.bind (run row27686Orientation.signs 10 0x82b992b898b682b6b286b2858273526392539840))).map Grid.toRows)
private def box27686_17_gram807_run64 : Option (Grid 12) := box27686_17_gram807_run64Rows.map Grid.ofRows
private theorem box27686_17_gram807_run64_eq : (box27686_17_gram807_run32.bind (run row27686Orientation.signs 10 0x82b992b898b682b6b286b2858273526392539840)) = box27686_17_gram807_run64 := by decide +kernel

private theorem box27686_17_gram807_run : box27686_17_gram805_right.bind (run row27686Orientation.signs 74 0x82b992b898b682b6b286b285827352639253984096408640321096b863872187608782b6528664a595749783a653b253763287a184a1408195418490649063709840864096b863a86087b586528664a5a685918385738273527381738073a653765387a185a184a1408185715471537184909180637098408640608764a581738073a653765387a175a184a154a1a471a3716370) = box27686_17_gram807_run64 :=
  run_from_eq row27686Orientation.signs 32 42 0x82b992b898b682b6b286b285827352639253984096408640321096b863872187608782b6528664a595749783a653b253763287a184a1408195418490649063709840864096b863a86087b586528664a5a685918385738273527381738073a653765387a185a184a1408185715471537184909180637098408640608764a581738073a653765387a175a184a154a1a471a3716370 box27686_17_gram807_run0_eq (run_from_eq row27686Orientation.signs 32 10 0x82b992b898b682b6b286b285827352639253984096408640321096b863872187608782b6528664a595749783a653b253763287a184a1408195418490649063709840864096b863a86087b586528664a5a6859183 box27686_17_gram807_run32_eq (box27686_17_gram807_run64_eq))

def box27686_17_gram807 : Tree 12 := .close 74 0x82b992b898b682b6b286b285827352639253984096408640321096b863872187608782b6528664a595749783a653b253763287a184a1408195418490649063709840864096b863a86087b586528664a5a685918385738273527381738073a653765387a185a184a1408185715471537184909180637098408640608764a581738073a653765387a175a184a154a1a471a3716370
private theorem box27686_17_gram807_checked : box27686_17_gram807.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram805_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram807_run (by decide +kernel)

def box27686_17_gram805 : Tree 12 := .split 48 0x60877653637060877653637060877653637060877653637060877653637060877653637060877653849063709830608781738073765387a1637081732173765387a153717541327063203210b3a881732173607287a175a15471a37140717031 1 10 (34295154944766) box27686_17_gram806 box27686_17_gram807
private theorem box27686_17_gram805_checked : box27686_17_gram805.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram803_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram805_run box27686_17_gram805_left_eq box27686_17_gram805_right_eq box27686_17_gram806_checked box27686_17_gram807_checked

def box27686_17_gram803 : Tree 12 := .split 4 0x9830807376536372 1 7 (-34295154944767) box27686_17_gram804 box27686_17_gram805
private theorem box27686_17_gram803_checked : box27686_17_gram803.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram799_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram803_run box27686_17_gram803_left_eq box27686_17_gram803_right_eq box27686_17_gram804_checked box27686_17_gram805_checked

def box27686_17_gram799 : Tree 12 := .split 4 0x84a787a175a1a471 3 7 (75957669076354) box27686_17_gram800 box27686_17_gram803
private theorem box27686_17_gram799_checked : box27686_17_gram799.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram798_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram799_run box27686_17_gram799_left_eq box27686_17_gram799_right_eq box27686_17_gram800_checked box27686_17_gram803_checked

private def box27686_17_gram808_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram798_right.bind (run row27686Orientation.signs 1 0x87a1))).map Grid.toRows)
private def box27686_17_gram808_run0 : Option (Grid 12) := box27686_17_gram808_run0Rows.map Grid.ofRows
private theorem box27686_17_gram808_run0_eq : (box27686_17_gram798_right.bind (run row27686Orientation.signs 1 0x87a1)) = box27686_17_gram808_run0 := by decide +kernel

private theorem box27686_17_gram808_run : box27686_17_gram798_right.bind (run row27686Orientation.signs 1 0x87a1) = box27686_17_gram808_run0 :=
  box27686_17_gram808_run0_eq

private def box27686_17_gram808_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram808_run0 0 0 3 7 (75957669076354) false).map Grid.toRows)
private def box27686_17_gram808_left : Option (Grid 12) := box27686_17_gram808_leftRows.map Grid.ofRows
private theorem box27686_17_gram808_left_eq : splitChild? row27686Orientation.signs box27686_17_gram808_run0 0 0 3 7 (75957669076354) false = box27686_17_gram808_left := by decide +kernel

private def box27686_17_gram808_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram808_run0 0 0 3 7 (75957669076354) true).map Grid.toRows)
private def box27686_17_gram808_right : Option (Grid 12) := box27686_17_gram808_rightRows.map Grid.ofRows
private theorem box27686_17_gram808_right_eq : splitChild? row27686Orientation.signs box27686_17_gram808_run0 0 0 3 7 (75957669076354) true = box27686_17_gram808_right := by decide +kernel

private def box27686_17_gram809_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram808_left.bind (run row27686Orientation.signs 11 0x321097832173983021303210807387a1817321737031))).map Grid.toRows)
private def box27686_17_gram809_run0 : Option (Grid 12) := box27686_17_gram809_run0Rows.map Grid.ofRows
private theorem box27686_17_gram809_run0_eq : (box27686_17_gram808_left.bind (run row27686Orientation.signs 11 0x321097832173983021303210807387a1817321737031)) = box27686_17_gram809_run0 := by decide +kernel

private theorem box27686_17_gram809_run : box27686_17_gram808_left.bind (run row27686Orientation.signs 11 0x321097832173983021303210807387a1817321737031) = box27686_17_gram809_run0 :=
  box27686_17_gram809_run0_eq

private def box27686_17_gram809_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram809_run0 0 0 1 7 (-34295154944767) false).map Grid.toRows)
private def box27686_17_gram809_left : Option (Grid 12) := box27686_17_gram809_leftRows.map Grid.ofRows
private theorem box27686_17_gram809_left_eq : splitChild? row27686Orientation.signs box27686_17_gram809_run0 0 0 1 7 (-34295154944767) false = box27686_17_gram809_left := by decide +kernel

private def box27686_17_gram809_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram809_run0 0 0 1 7 (-34295154944767) true).map Grid.toRows)
private def box27686_17_gram809_right : Option (Grid 12) := box27686_17_gram809_rightRows.map Grid.ofRows
private theorem box27686_17_gram809_right_eq : splitChild? row27686Orientation.signs box27686_17_gram809_run0 0 0 1 7 (-34295154944767) true = box27686_17_gram809_right := by decide +kernel

private def box27686_17_gram810_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram809_left.bind (run row27686Orientation.signs 18 0x87a187919741719491748193978391839173817387a19871917481939783987191749173))).map Grid.toRows)
private def box27686_17_gram810_run0 : Option (Grid 12) := box27686_17_gram810_run0Rows.map Grid.ofRows
private theorem box27686_17_gram810_run0_eq : (box27686_17_gram809_left.bind (run row27686Orientation.signs 18 0x87a187919741719491748193978391839173817387a19871917481939783987191749173)) = box27686_17_gram810_run0 := by decide +kernel

private theorem box27686_17_gram810_run : box27686_17_gram809_left.bind (run row27686Orientation.signs 18 0x87a187919741719491748193978391839173817387a19871917481939783987191749173) = box27686_17_gram810_run0 :=
  box27686_17_gram810_run0_eq

def box27686_17_gram810 : Tree 12 := .close 18 0x87a187919741719491748193978391839173817387a19871917481939783987191749173
private theorem box27686_17_gram810_checked : box27686_17_gram810.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram809_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram810_run (by decide +kernel)

private def box27686_17_gram811_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram809_right.bind (run row27686Orientation.signs 15 0x321085712130321021306320321053712130321081732173607275a17031))).map Grid.toRows)
private def box27686_17_gram811_run0 : Option (Grid 12) := box27686_17_gram811_run0Rows.map Grid.ofRows
private theorem box27686_17_gram811_run0_eq : (box27686_17_gram809_right.bind (run row27686Orientation.signs 15 0x321085712130321021306320321053712130321081732173607275a17031)) = box27686_17_gram811_run0 := by decide +kernel

private theorem box27686_17_gram811_run : box27686_17_gram809_right.bind (run row27686Orientation.signs 15 0x321085712130321021306320321053712130321081732173607275a17031) = box27686_17_gram811_run0 :=
  box27686_17_gram811_run0_eq

private def box27686_17_gram811_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram811_run0 0 0 1 10 (57337508458918) false).map Grid.toRows)
private def box27686_17_gram811_left : Option (Grid 12) := box27686_17_gram811_leftRows.map Grid.ofRows
private theorem box27686_17_gram811_left_eq : splitChild? row27686Orientation.signs box27686_17_gram811_run0 0 0 1 10 (57337508458918) false = box27686_17_gram811_left := by decide +kernel

private def box27686_17_gram811_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram811_run0 0 0 1 10 (57337508458918) true).map Grid.toRows)
private def box27686_17_gram811_right : Option (Grid 12) := box27686_17_gram811_rightRows.map Grid.ofRows
private theorem box27686_17_gram811_right_eq : splitChild? row27686Orientation.signs box27686_17_gram811_run0 0 0 1 10 (57337508458918) true = box27686_17_gram811_right := by decide +kernel

private def box27686_17_gram812_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram811_left.bind (run row27686Orientation.signs 25 0x1063637260727651638761876175763263a88673a653635276326371537161a5a685857352738173765387a185a175a1a371))).map Grid.toRows)
private def box27686_17_gram812_run0 : Option (Grid 12) := box27686_17_gram812_run0Rows.map Grid.ofRows
private theorem box27686_17_gram812_run0_eq : (box27686_17_gram811_left.bind (run row27686Orientation.signs 25 0x1063637260727651638761876175763263a88673a653635276326371537161a5a685857352738173765387a185a175a1a371)) = box27686_17_gram812_run0 := by decide +kernel

private theorem box27686_17_gram812_run : box27686_17_gram811_left.bind (run row27686Orientation.signs 25 0x1063637260727651638761876175763263a88673a653635276326371537161a5a685857352738173765387a185a175a1a371) = box27686_17_gram812_run0 :=
  box27686_17_gram812_run0_eq

def box27686_17_gram812 : Tree 12 := .close 25 0x1063637260727651638761876175763263a88673a653635276326371537161a5a685857352738173765387a185a175a1a371
private theorem box27686_17_gram812_checked : box27686_17_gram812.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram811_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram812_run (by decide +kernel)

private def box27686_17_gram813_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram811_right.bind (run row27686Orientation.signs 27 0x763276a1a6716371a6516387618761758173763287a163a886a5a68585738173a6537653635287a185a153715273817387a175a1a371))).map Grid.toRows)
private def box27686_17_gram813_run0 : Option (Grid 12) := box27686_17_gram813_run0Rows.map Grid.ofRows
private theorem box27686_17_gram813_run0_eq : (box27686_17_gram811_right.bind (run row27686Orientation.signs 27 0x763276a1a6716371a6516387618761758173763287a163a886a5a68585738173a6537653635287a185a153715273817387a175a1a371)) = box27686_17_gram813_run0 := by decide +kernel

private theorem box27686_17_gram813_run : box27686_17_gram811_right.bind (run row27686Orientation.signs 27 0x763276a1a6716371a6516387618761758173763287a163a886a5a68585738173a6537653635287a185a153715273817387a175a1a371) = box27686_17_gram813_run0 :=
  box27686_17_gram813_run0_eq

def box27686_17_gram813 : Tree 12 := .close 27 0x763276a1a6716371a6516387618761758173763287a163a886a5a68585738173a6537653635287a185a153715273817387a175a1a371
private theorem box27686_17_gram813_checked : box27686_17_gram813.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram811_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram813_run (by decide +kernel)

def box27686_17_gram811 : Tree 12 := .split 15 0x321085712130321021306320321053712130321081732173607275a17031 1 10 (57337508458918) box27686_17_gram812 box27686_17_gram813
private theorem box27686_17_gram811_checked : box27686_17_gram811.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram809_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram811_run box27686_17_gram811_left_eq box27686_17_gram811_right_eq box27686_17_gram812_checked box27686_17_gram813_checked

def box27686_17_gram809 : Tree 12 := .split 11 0x321097832173983021303210807387a1817321737031 1 7 (-34295154944767) box27686_17_gram810 box27686_17_gram811
private theorem box27686_17_gram809_checked : box27686_17_gram809.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram808_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram809_run box27686_17_gram809_left_eq box27686_17_gram809_right_eq box27686_17_gram810_checked box27686_17_gram811_checked

private def box27686_17_gram814_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram808_right.bind (run row27686Orientation.signs 6 0x213097833270983080737031))).map Grid.toRows)
private def box27686_17_gram814_run0 : Option (Grid 12) := box27686_17_gram814_run0Rows.map Grid.ofRows
private theorem box27686_17_gram814_run0_eq : (box27686_17_gram808_right.bind (run row27686Orientation.signs 6 0x213097833270983080737031)) = box27686_17_gram814_run0 := by decide +kernel

private theorem box27686_17_gram814_run : box27686_17_gram808_right.bind (run row27686Orientation.signs 6 0x213097833270983080737031) = box27686_17_gram814_run0 :=
  box27686_17_gram814_run0_eq

private def box27686_17_gram814_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram814_run0 0 0 1 7 (-34295154944767) false).map Grid.toRows)
private def box27686_17_gram814_left : Option (Grid 12) := box27686_17_gram814_leftRows.map Grid.ofRows
private theorem box27686_17_gram814_left_eq : splitChild? row27686Orientation.signs box27686_17_gram814_run0 0 0 1 7 (-34295154944767) false = box27686_17_gram814_left := by decide +kernel

private def box27686_17_gram814_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram814_run0 0 0 1 7 (-34295154944767) true).map Grid.toRows)
private def box27686_17_gram814_right : Option (Grid 12) := box27686_17_gram814_rightRows.map Grid.ofRows
private theorem box27686_17_gram814_right_eq : splitChild? row27686Orientation.signs box27686_17_gram814_run0 0 0 1 7 (-34295154944767) true = box27686_17_gram814_right := by decide +kernel

private def box27686_17_gram815_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram814_left.bind (run row27686Orientation.signs 32 0x874184909810719491748193978391838173807387a140818731903198109174849381939783918381738073984387a184a198714371973184a743a7917491738173a471a3717031))).map Grid.toRows)
private def box27686_17_gram815_run0 : Option (Grid 12) := box27686_17_gram815_run0Rows.map Grid.ofRows
private theorem box27686_17_gram815_run0_eq : (box27686_17_gram814_left.bind (run row27686Orientation.signs 32 0x874184909810719491748193978391838173807387a140818731903198109174849381939783918381738073984387a184a198714371973184a743a7917491738173a471a3717031)) = box27686_17_gram815_run0 := by decide +kernel

private def box27686_17_gram815_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram815_run0.bind (run row27686Orientation.signs 4 0x8741849098107194))).map Grid.toRows)
private def box27686_17_gram815_run32 : Option (Grid 12) := box27686_17_gram815_run32Rows.map Grid.ofRows
private theorem box27686_17_gram815_run32_eq : (box27686_17_gram815_run0.bind (run row27686Orientation.signs 4 0x8741849098107194)) = box27686_17_gram815_run32 := by decide +kernel

private theorem box27686_17_gram815_run : box27686_17_gram814_left.bind (run row27686Orientation.signs 36 0x874184909810719491748193978391838173807387a140818731903198109174849381939783918381738073984387a184a198714371973184a743a7917491738173a471a3717031) = box27686_17_gram815_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x874184909810719491748193978391838173807387a140818731903198109174849381939783918381738073984387a184a198714371973184a743a7917491738173a471a3717031 box27686_17_gram815_run0_eq (box27686_17_gram815_run32_eq)

def box27686_17_gram815 : Tree 12 := .close 36 0x874184909810719491748193978391838173807387a140818731903198109174849381939783918381738073984387a184a198714371973184a743a7917491738173a471a3717031
private theorem box27686_17_gram815_checked : box27686_17_gram815.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram814_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram815_run (by decide +kernel)

private def box27686_17_gram816_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram814_right.bind (run row27686Orientation.signs 14 0x8173607287a17653537132706320321081732173607275a140717031))).map Grid.toRows)
private def box27686_17_gram816_run0 : Option (Grid 12) := box27686_17_gram816_run0Rows.map Grid.ofRows
private theorem box27686_17_gram816_run0_eq : (box27686_17_gram814_right.bind (run row27686Orientation.signs 14 0x8173607287a17653537132706320321081732173607275a140717031)) = box27686_17_gram816_run0 := by decide +kernel

private theorem box27686_17_gram816_run : box27686_17_gram814_right.bind (run row27686Orientation.signs 14 0x8173607287a17653537132706320321081732173607275a140717031) = box27686_17_gram816_run0 :=
  box27686_17_gram816_run0_eq

private def box27686_17_gram816_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram816_run0 0 0 1 10 (57337508458918) false).map Grid.toRows)
private def box27686_17_gram816_left : Option (Grid 12) := box27686_17_gram816_leftRows.map Grid.ofRows
private theorem box27686_17_gram816_left_eq : splitChild? row27686Orientation.signs box27686_17_gram816_run0 0 0 1 10 (57337508458918) false = box27686_17_gram816_left := by decide +kernel

private def box27686_17_gram816_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram816_run0 0 0 1 10 (57337508458918) true).map Grid.toRows)
private def box27686_17_gram816_right : Option (Grid 12) := box27686_17_gram816_rightRows.map Grid.ofRows
private theorem box27686_17_gram816_right_eq : splitChild? row27686Orientation.signs box27686_17_gram816_run0 0 0 1 10 (57337508458918) true = box27686_17_gram816_right := by decide +kernel

private def box27686_17_gram817_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram816_left.bind (run row27686Orientation.signs 32 0x98b686719840964096b86487608764a56175817376324081a67186716471637163876187a6856175763285a184a1638761a5763263a8a65363525286637287a19840864064a58573827381738073a65387a184a14081645184906370984061a5a68585735273817380737653637287a185a184a154715371857384738173765387a175a1a471a371))).map Grid.toRows)
private def box27686_17_gram817_run0 : Option (Grid 12) := box27686_17_gram817_run0Rows.map Grid.ofRows
private theorem box27686_17_gram817_run0_eq : (box27686_17_gram816_left.bind (run row27686Orientation.signs 32 0x98b686719840964096b86487608764a56175817376324081a67186716471637163876187a6856175763285a184a1638761a5763263a8a65363525286637287a19840864064a58573827381738073a65387a184a14081645184906370984061a5a68585735273817380737653637287a185a184a154715371857384738173765387a175a1a471a371)) = box27686_17_gram817_run0 := by decide +kernel

private def box27686_17_gram817_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram817_run0.bind (run row27686Orientation.signs 32 0x98b686719840964096b86487608764a56175817376324081a67186716471637163876187a6856175763285a184a1638761a5763263a8a65363525286637287a19840864064a58573))).map Grid.toRows)
private def box27686_17_gram817_run32 : Option (Grid 12) := box27686_17_gram817_run32Rows.map Grid.ofRows
private theorem box27686_17_gram817_run32_eq : (box27686_17_gram817_run0.bind (run row27686Orientation.signs 32 0x98b686719840964096b86487608764a56175817376324081a67186716471637163876187a6856175763285a184a1638761a5763263a8a65363525286637287a19840864064a58573)) = box27686_17_gram817_run32 := by decide +kernel

private def box27686_17_gram817_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram817_run32.bind (run row27686Orientation.signs 4 0x98b6867198409640))).map Grid.toRows)
private def box27686_17_gram817_run64 : Option (Grid 12) := box27686_17_gram817_run64Rows.map Grid.ofRows
private theorem box27686_17_gram817_run64_eq : (box27686_17_gram817_run32.bind (run row27686Orientation.signs 4 0x98b6867198409640)) = box27686_17_gram817_run64 := by decide +kernel

private theorem box27686_17_gram817_run : box27686_17_gram816_left.bind (run row27686Orientation.signs 68 0x98b686719840964096b86487608764a56175817376324081a67186716471637163876187a6856175763285a184a1638761a5763263a8a65363525286637287a19840864064a58573827381738073a65387a184a14081645184906370984061a5a68585735273817380737653637287a185a184a154715371857384738173765387a175a1a471a371) = box27686_17_gram817_run64 :=
  run_from_eq row27686Orientation.signs 32 36 0x98b686719840964096b86487608764a56175817376324081a67186716471637163876187a6856175763285a184a1638761a5763263a8a65363525286637287a19840864064a58573827381738073a65387a184a14081645184906370984061a5a68585735273817380737653637287a185a184a154715371857384738173765387a175a1a471a371 box27686_17_gram817_run0_eq (run_from_eq row27686Orientation.signs 32 4 0x98b686719840964096b86487608764a56175817376324081a67186716471637163876187a6856175763285a184a1638761a5763263a8a65363525286637287a19840864064a58573 box27686_17_gram817_run32_eq (box27686_17_gram817_run64_eq))

def box27686_17_gram817 : Tree 12 := .close 68 0x98b686719840964096b86487608764a56175817376324081a67186716471637163876187a6856175763285a184a1638761a5763263a8a65363525286637287a19840864064a58573827381738073a65387a184a14081645184906370984061a5a68585735273817380737653637287a185a184a154715371857384738173765387a175a1a471a371
private theorem box27686_17_gram817_checked : box27686_17_gram817.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram816_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram817_run (by decide +kernel)

private def box27686_17_gram818_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram816_right.bind (run row27686Orientation.signs 32 0x807387a140816451849064a561a5a68585a184a14081978385738173807387a1817387a184a152738173a653637287a1547153718490983084a78173807387a175a1a471a371))).map Grid.toRows)
private def box27686_17_gram818_run0 : Option (Grid 12) := box27686_17_gram818_run0Rows.map Grid.ofRows
private theorem box27686_17_gram818_run0_eq : (box27686_17_gram816_right.bind (run row27686Orientation.signs 32 0x807387a140816451849064a561a5a68585a184a14081978385738173807387a1817387a184a152738173a653637287a1547153718490983084a78173807387a175a1a471a371)) = box27686_17_gram818_run0 := by decide +kernel

private def box27686_17_gram818_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram818_run0.bind (run row27686Orientation.signs 3 0x807387a14081))).map Grid.toRows)
private def box27686_17_gram818_run32 : Option (Grid 12) := box27686_17_gram818_run32Rows.map Grid.ofRows
private theorem box27686_17_gram818_run32_eq : (box27686_17_gram818_run0.bind (run row27686Orientation.signs 3 0x807387a14081)) = box27686_17_gram818_run32 := by decide +kernel

private theorem box27686_17_gram818_run : box27686_17_gram816_right.bind (run row27686Orientation.signs 35 0x807387a140816451849064a561a5a68585a184a14081978385738173807387a1817387a184a152738173a653637287a1547153718490983084a78173807387a175a1a471a371) = box27686_17_gram818_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x807387a140816451849064a561a5a68585a184a14081978385738173807387a1817387a184a152738173a653637287a1547153718490983084a78173807387a175a1a471a371 box27686_17_gram818_run0_eq (box27686_17_gram818_run32_eq)

private def box27686_17_gram818_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram818_run32 0 0 3 7 (81919266222924) false).map Grid.toRows)
private def box27686_17_gram818_left : Option (Grid 12) := box27686_17_gram818_leftRows.map Grid.ofRows
private theorem box27686_17_gram818_left_eq : splitChild? row27686Orientation.signs box27686_17_gram818_run32 0 0 3 7 (81919266222924) false = box27686_17_gram818_left := by decide +kernel

private def box27686_17_gram818_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram818_run32 0 0 3 7 (81919266222924) true).map Grid.toRows)
private def box27686_17_gram818_right : Option (Grid 12) := box27686_17_gram818_rightRows.map Grid.ofRows
private theorem box27686_17_gram818_right_eq : splitChild? row27686Orientation.signs box27686_17_gram818_run32 0 0 3 7 (81919266222924) true = box27686_17_gram818_right := by decide +kernel

private def box27686_17_gram819_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram818_left.bind (run row27686Orientation.signs 32 0x52868576867382736352763287a185a1321063a85286a6858265867385738273527381732173a6536352763287a185a1327063a8a685857352738173a65376536352a3715371703132708640))).map Grid.toRows)
private def box27686_17_gram819_run0 : Option (Grid 12) := box27686_17_gram819_run0Rows.map Grid.ofRows
private theorem box27686_17_gram819_run0_eq : (box27686_17_gram818_left.bind (run row27686Orientation.signs 32 0x52868576867382736352763287a185a1321063a85286a6858265867385738273527381732173a6536352763287a185a1327063a8a685857352738173a65376536352a3715371703132708640)) = box27686_17_gram819_run0 := by decide +kernel

private def box27686_17_gram819_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram819_run0.bind (run row27686Orientation.signs 6 0x528685768673827363527632))).map Grid.toRows)
private def box27686_17_gram819_run32 : Option (Grid 12) := box27686_17_gram819_run32Rows.map Grid.ofRows
private theorem box27686_17_gram819_run32_eq : (box27686_17_gram819_run0.bind (run row27686Orientation.signs 6 0x528685768673827363527632)) = box27686_17_gram819_run32 := by decide +kernel

private theorem box27686_17_gram819_run : box27686_17_gram818_left.bind (run row27686Orientation.signs 38 0x52868576867382736352763287a185a1321063a85286a6858265867385738273527381732173a6536352763287a185a1327063a8a685857352738173a65376536352a3715371703132708640) = box27686_17_gram819_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x52868576867382736352763287a185a1321063a85286a6858265867385738273527381732173a6536352763287a185a1327063a8a685857352738173a65376536352a3715371703132708640 box27686_17_gram819_run0_eq (box27686_17_gram819_run32_eq)

def box27686_17_gram819 : Tree 12 := .close 38 0x52868576867382736352763287a185a1321063a85286a6858265867385738273527381732173a6536352763287a185a1327063a8a685857352738173a65376536352a3715371703132708640
private theorem box27686_17_gram819_checked : box27686_17_gram819.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram818_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram819_run (by decide +kernel)

private def box27686_17_gram820_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram818_right.bind (run row27686Orientation.signs 32 0x86b996b898b696759783867363527632954196b863a85286a68591838673857382738173a6536352763287a185a13270984063a8a68585735273917381738073a65376536352a371537170318640))).map Grid.toRows)
private def box27686_17_gram820_run0 : Option (Grid 12) := box27686_17_gram820_run0Rows.map Grid.ofRows
private theorem box27686_17_gram820_run0_eq : (box27686_17_gram818_right.bind (run row27686Orientation.signs 32 0x86b996b898b696759783867363527632954196b863a85286a68591838673857382738173a6536352763287a185a13270984063a8a68585735273917381738073a65376536352a371537170318640)) = box27686_17_gram820_run0 := by decide +kernel

private def box27686_17_gram820_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram820_run0.bind (run row27686Orientation.signs 7 0x86b996b898b69675978386736352))).map Grid.toRows)
private def box27686_17_gram820_run32 : Option (Grid 12) := box27686_17_gram820_run32Rows.map Grid.ofRows
private theorem box27686_17_gram820_run32_eq : (box27686_17_gram820_run0.bind (run row27686Orientation.signs 7 0x86b996b898b69675978386736352)) = box27686_17_gram820_run32 := by decide +kernel

private theorem box27686_17_gram820_run : box27686_17_gram818_right.bind (run row27686Orientation.signs 39 0x86b996b898b696759783867363527632954196b863a85286a68591838673857382738173a6536352763287a185a13270984063a8a68585735273917381738073a65376536352a371537170318640) = box27686_17_gram820_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x86b996b898b696759783867363527632954196b863a85286a68591838673857382738173a6536352763287a185a13270984063a8a68585735273917381738073a65376536352a371537170318640 box27686_17_gram820_run0_eq (box27686_17_gram820_run32_eq)

def box27686_17_gram820 : Tree 12 := .close 39 0x86b996b898b696759783867363527632954196b863a85286a68591838673857382738173a6536352763287a185a13270984063a8a68585735273917381738073a65376536352a371537170318640
private theorem box27686_17_gram820_checked : box27686_17_gram820.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram818_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram820_run (by decide +kernel)

def box27686_17_gram818 : Tree 12 := .split 35 0x807387a140816451849064a561a5a68585a184a14081978385738173807387a1817387a184a152738173a653637287a1547153718490983084a78173807387a175a1a471a371 3 7 (81919266222924) box27686_17_gram819 box27686_17_gram820
private theorem box27686_17_gram818_checked : box27686_17_gram818.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram816_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram818_run box27686_17_gram818_left_eq box27686_17_gram818_right_eq box27686_17_gram819_checked box27686_17_gram820_checked

def box27686_17_gram816 : Tree 12 := .split 14 0x8173607287a17653537132706320321081732173607275a140717031 1 10 (57337508458918) box27686_17_gram817 box27686_17_gram818
private theorem box27686_17_gram816_checked : box27686_17_gram816.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram814_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram816_run box27686_17_gram816_left_eq box27686_17_gram816_right_eq box27686_17_gram817_checked box27686_17_gram818_checked

def box27686_17_gram814 : Tree 12 := .split 6 0x213097833270983080737031 1 7 (-34295154944767) box27686_17_gram815 box27686_17_gram816
private theorem box27686_17_gram814_checked : box27686_17_gram814.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram808_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram814_run box27686_17_gram814_left_eq box27686_17_gram814_right_eq box27686_17_gram815_checked box27686_17_gram816_checked

def box27686_17_gram808 : Tree 12 := .split 1 0x87a1 3 7 (75957669076354) box27686_17_gram809 box27686_17_gram814
private theorem box27686_17_gram808_checked : box27686_17_gram808.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram798_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram808_run box27686_17_gram808_left_eq box27686_17_gram808_right_eq box27686_17_gram809_checked box27686_17_gram814_checked

def box27686_17_gram798 : Tree 12 := .split 3 0x923032707031 1 10 (45816331701842) box27686_17_gram799 box27686_17_gram808
private theorem box27686_17_gram798_checked : box27686_17_gram798.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram796_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram798_run box27686_17_gram798_left_eq box27686_17_gram798_right_eq box27686_17_gram799_checked box27686_17_gram808_checked

def box27686_17_gram796 : Tree 12 := .split 0 0x0 1 7 (-45816331701843) box27686_17_gram797 box27686_17_gram798
theorem box27686_17_gram796_checked : box27686_17_gram796.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram795_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram796_run box27686_17_gram796_left_eq box27686_17_gram796_right_eq box27686_17_gram797_checked box27686_17_gram798_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
