module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box02.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box02.Bounds

/-! # Gram checks for row 36647 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_2_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram140_left.bind (run row36647Orientation.signs 3 0x615221a5a265))).map Grid.toRows)
private def box36647_2_gram141_run0 : Option (Grid 11) := box36647_2_gram141_run0Rows.map Grid.ofRows
private theorem box36647_2_gram141_run0_eq : (box36647_2_gram140_left.bind (run row36647Orientation.signs 3 0x615221a5a265)) = box36647_2_gram141_run0 := by decide +kernel

private theorem box36647_2_gram141_run : box36647_2_gram140_left.bind (run row36647Orientation.signs 3 0x615221a5a265) = box36647_2_gram141_run0 :=
  box36647_2_gram141_run0_eq

private def box36647_2_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram141_run0 0 0 4 5 (14746568900760) false).map Grid.toRows)
private def box36647_2_gram141_left : Option (Grid 11) := box36647_2_gram141_leftRows.map Grid.ofRows
private theorem box36647_2_gram141_left_eq : splitChild? row36647Orientation.signs box36647_2_gram141_run0 0 0 4 5 (14746568900760) false = box36647_2_gram141_left := by decide +kernel

private def box36647_2_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram141_run0 0 0 4 5 (14746568900760) true).map Grid.toRows)
private def box36647_2_gram141_right : Option (Grid 11) := box36647_2_gram141_rightRows.map Grid.ofRows
private theorem box36647_2_gram141_right_eq : splitChild? row36647Orientation.signs box36647_2_gram141_run0 0 0 4 5 (14746568900760) true = box36647_2_gram141_right := by decide +kernel

private def box36647_2_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram141_left.bind (run row36647Orientation.signs 4 0x42a69154a4514251))).map Grid.toRows)
private def box36647_2_gram142_run0 : Option (Grid 11) := box36647_2_gram142_run0Rows.map Grid.ofRows
private theorem box36647_2_gram142_run0_eq : (box36647_2_gram141_left.bind (run row36647Orientation.signs 4 0x42a69154a4514251)) = box36647_2_gram142_run0 := by decide +kernel

private theorem box36647_2_gram142_run : box36647_2_gram141_left.bind (run row36647Orientation.signs 4 0x42a69154a4514251) = box36647_2_gram142_run0 :=
  box36647_2_gram142_run0_eq

private def box36647_2_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram142_run0 0 0 4 6 (-169684363381541) false).map Grid.toRows)
private def box36647_2_gram142_left : Option (Grid 11) := box36647_2_gram142_leftRows.map Grid.ofRows
private theorem box36647_2_gram142_left_eq : splitChild? row36647Orientation.signs box36647_2_gram142_run0 0 0 4 6 (-169684363381541) false = box36647_2_gram142_left := by decide +kernel

private def box36647_2_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram142_run0 0 0 4 6 (-169684363381541) true).map Grid.toRows)
private def box36647_2_gram142_right : Option (Grid 11) := box36647_2_gram142_rightRows.map Grid.ofRows
private theorem box36647_2_gram142_right_eq : splitChild? row36647Orientation.signs box36647_2_gram142_run0 0 0 4 6 (-169684363381541) true = box36647_2_gram142_right := by decide +kernel

private def box36647_2_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram142_left.bind (run row36647Orientation.signs 3 0x82a686946194))).map Grid.toRows)
private def box36647_2_gram143_run0 : Option (Grid 11) := box36647_2_gram143_run0Rows.map Grid.ofRows
private theorem box36647_2_gram143_run0_eq : (box36647_2_gram142_left.bind (run row36647Orientation.signs 3 0x82a686946194)) = box36647_2_gram143_run0 := by decide +kernel

private theorem box36647_2_gram143_run : box36647_2_gram142_left.bind (run row36647Orientation.signs 3 0x82a686946194) = box36647_2_gram143_run0 :=
  box36647_2_gram143_run0_eq

private def box36647_2_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram143_run0 0 0 5 6 (156772880508141) false).map Grid.toRows)
private def box36647_2_gram143_left : Option (Grid 11) := box36647_2_gram143_leftRows.map Grid.ofRows
private theorem box36647_2_gram143_left_eq : splitChild? row36647Orientation.signs box36647_2_gram143_run0 0 0 5 6 (156772880508141) false = box36647_2_gram143_left := by decide +kernel

private def box36647_2_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram143_run0 0 0 5 6 (156772880508141) true).map Grid.toRows)
private def box36647_2_gram143_right : Option (Grid 11) := box36647_2_gram143_rightRows.map Grid.ofRows
private theorem box36647_2_gram143_right_eq : splitChild? row36647Orientation.signs box36647_2_gram143_run0 0 0 5 6 (156772880508141) true = box36647_2_gram143_right := by decide +kernel

private def box36647_2_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram143_left.bind (run row36647Orientation.signs 8 0x84a2a482821082a642858065508486546052821085a682a681a68065508486548054506260525061405185a686545062615285a62165806586546052506185a621a686a461949154615221a6a465a26542659564))).map Grid.toRows)
private def box36647_2_gram144_run0 : Option (Grid 11) := box36647_2_gram144_run0Rows.map Grid.ofRows
private theorem box36647_2_gram144_run0_eq : (box36647_2_gram143_left.bind (run row36647Orientation.signs 8 0x84a2a482821082a642858065508486546052821085a682a681a68065508486548054506260525061405185a686545062615285a62165806586546052506185a621a686a461949154615221a6a465a26542659564)) = box36647_2_gram144_run0 := by decide +kernel

private def box36647_2_gram144_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram144_run0.bind (run row36647Orientation.signs 8 0x84a2a482821082a642858065508486546052821085a682a681a68065508486548054506260525061405185a686545062615285a62165806586546052506185a621a686a4))).map Grid.toRows)
private def box36647_2_gram144_run8 : Option (Grid 11) := box36647_2_gram144_run8Rows.map Grid.ofRows
private theorem box36647_2_gram144_run8_eq : (box36647_2_gram144_run0.bind (run row36647Orientation.signs 8 0x84a2a482821082a642858065508486546052821085a682a681a68065508486548054506260525061405185a686545062615285a62165806586546052506185a621a686a4)) = box36647_2_gram144_run8 := by decide +kernel

private def box36647_2_gram144_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram144_run8.bind (run row36647Orientation.signs 8 0x84a2a482821082a642858065508486546052821085a682a681a68065508486548054506260525061405185a686545062615285a6))).map Grid.toRows)
private def box36647_2_gram144_run16 : Option (Grid 11) := box36647_2_gram144_run16Rows.map Grid.ofRows
private theorem box36647_2_gram144_run16_eq : (box36647_2_gram144_run8.bind (run row36647Orientation.signs 8 0x84a2a482821082a642858065508486546052821085a682a681a68065508486548054506260525061405185a686545062615285a6)) = box36647_2_gram144_run16 := by decide +kernel

private def box36647_2_gram144_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram144_run16.bind (run row36647Orientation.signs 8 0x84a2a482821082a642858065508486546052821085a682a681a680655084865480545062))).map Grid.toRows)
private def box36647_2_gram144_run24 : Option (Grid 11) := box36647_2_gram144_run24Rows.map Grid.ofRows
private theorem box36647_2_gram144_run24_eq : (box36647_2_gram144_run16.bind (run row36647Orientation.signs 8 0x84a2a482821082a642858065508486546052821085a682a681a680655084865480545062)) = box36647_2_gram144_run24 := by decide +kernel

private def box36647_2_gram144_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram144_run24.bind (run row36647Orientation.signs 8 0x84a2a482821082a6428580655084865460528210))).map Grid.toRows)
private def box36647_2_gram144_run32 : Option (Grid 11) := box36647_2_gram144_run32Rows.map Grid.ofRows
private theorem box36647_2_gram144_run32_eq : (box36647_2_gram144_run24.bind (run row36647Orientation.signs 8 0x84a2a482821082a6428580655084865460528210)) = box36647_2_gram144_run32 := by decide +kernel

private def box36647_2_gram144_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram144_run32.bind (run row36647Orientation.signs 2 0x84a2a482))).map Grid.toRows)
private def box36647_2_gram144_run40 : Option (Grid 11) := box36647_2_gram144_run40Rows.map Grid.ofRows
private theorem box36647_2_gram144_run40_eq : (box36647_2_gram144_run32.bind (run row36647Orientation.signs 2 0x84a2a482)) = box36647_2_gram144_run40 := by decide +kernel

private theorem box36647_2_gram144_run : box36647_2_gram143_left.bind (run row36647Orientation.signs 42 0x84a2a482821082a642858065508486546052821085a682a681a68065508486548054506260525061405185a686545062615285a62165806586546052506185a621a686a461949154615221a6a465a26542659564) = box36647_2_gram144_run40 :=
  run_from_eq row36647Orientation.signs 8 34 0x84a2a482821082a642858065508486546052821085a682a681a68065508486548054506260525061405185a686545062615285a62165806586546052506185a621a686a461949154615221a6a465a26542659564 box36647_2_gram144_run0_eq (run_from_eq row36647Orientation.signs 8 26 0x84a2a482821082a642858065508486546052821085a682a681a68065508486548054506260525061405185a686545062615285a62165806586546052506185a621a686a4 box36647_2_gram144_run8_eq (run_from_eq row36647Orientation.signs 8 18 0x84a2a482821082a642858065508486546052821085a682a681a68065508486548054506260525061405185a686545062615285a6 box36647_2_gram144_run16_eq (run_from_eq row36647Orientation.signs 8 10 0x84a2a482821082a642858065508486546052821085a682a681a680655084865480545062 box36647_2_gram144_run24_eq (run_from_eq row36647Orientation.signs 8 2 0x84a2a482821082a6428580655084865460528210 box36647_2_gram144_run32_eq (box36647_2_gram144_run40_eq)))))

def box36647_2_gram144 : Tree 11 := .close 42 0x84a2a482821082a642858065508486546052821085a682a681a68065508486548054506260525061405185a686545062615285a62165806586546052506185a621a686a461949154615221a6a465a26542659564
private theorem box36647_2_gram144_checked : box36647_2_gram144.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram143_left = true :=
  Tree.checkToFrom_close_eq box36647_2_gram144_run (by decide +kernel)

private def box36647_2_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram143_right.bind (run row36647Orientation.signs 8 0x85a6927676a586a4a75221a5a465a265))).map Grid.toRows)
private def box36647_2_gram145_run0 : Option (Grid 11) := box36647_2_gram145_run0Rows.map Grid.ofRows
private theorem box36647_2_gram145_run0_eq : (box36647_2_gram143_right.bind (run row36647Orientation.signs 8 0x85a6927676a586a4a75221a5a465a265)) = box36647_2_gram145_run0 := by decide +kernel

private theorem box36647_2_gram145_run : box36647_2_gram143_right.bind (run row36647Orientation.signs 8 0x85a6927676a586a4a75221a5a465a265) = box36647_2_gram145_run0 :=
  box36647_2_gram145_run0_eq

private def box36647_2_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram145_run0 0 0 4 5 (1835086027362) false).map Grid.toRows)
private def box36647_2_gram145_left : Option (Grid 11) := box36647_2_gram145_leftRows.map Grid.ofRows
private theorem box36647_2_gram145_left_eq : splitChild? row36647Orientation.signs box36647_2_gram145_run0 0 0 4 5 (1835086027362) false = box36647_2_gram145_left := by decide +kernel

private def box36647_2_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram145_run0 0 0 4 5 (1835086027362) true).map Grid.toRows)
private def box36647_2_gram145_right : Option (Grid 11) := box36647_2_gram145_rightRows.map Grid.ofRows
private theorem box36647_2_gram145_right_eq : splitChild? row36647Orientation.signs box36647_2_gram145_run0 0 0 4 5 (1835086027362) true = box36647_2_gram145_right := by decide +kernel

private def box36647_2_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram145_left.bind (run row36647Orientation.signs 8 0x86528542821085a6806581945084865482549154815421548054605285a642658065956486545062605240515041))).map Grid.toRows)
private def box36647_2_gram146_run0 : Option (Grid 11) := box36647_2_gram146_run0Rows.map Grid.ofRows
private theorem box36647_2_gram146_run0_eq : (box36647_2_gram145_left.bind (run row36647Orientation.signs 8 0x86528542821085a6806581945084865482549154815421548054605285a642658065956486545062605240515041)) = box36647_2_gram146_run0 := by decide +kernel

private def box36647_2_gram146_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram146_run0.bind (run row36647Orientation.signs 8 0x86528542821085a6806581945084865482549154815421548054605285a6))).map Grid.toRows)
private def box36647_2_gram146_run8 : Option (Grid 11) := box36647_2_gram146_run8Rows.map Grid.ofRows
private theorem box36647_2_gram146_run8_eq : (box36647_2_gram146_run0.bind (run row36647Orientation.signs 8 0x86528542821085a6806581945084865482549154815421548054605285a6)) = box36647_2_gram146_run8 := by decide +kernel

private def box36647_2_gram146_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram146_run8.bind (run row36647Orientation.signs 7 0x86528542821085a6806581945084))).map Grid.toRows)
private def box36647_2_gram146_run16 : Option (Grid 11) := box36647_2_gram146_run16Rows.map Grid.ofRows
private theorem box36647_2_gram146_run16_eq : (box36647_2_gram146_run8.bind (run row36647Orientation.signs 7 0x86528542821085a6806581945084)) = box36647_2_gram146_run16 := by decide +kernel

private theorem box36647_2_gram146_run : box36647_2_gram145_left.bind (run row36647Orientation.signs 23 0x86528542821085a6806581945084865482549154815421548054605285a642658065956486545062605240515041) = box36647_2_gram146_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x86528542821085a6806581945084865482549154815421548054605285a642658065956486545062605240515041 box36647_2_gram146_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x86528542821085a6806581945084865482549154815421548054605285a6 box36647_2_gram146_run8_eq (box36647_2_gram146_run16_eq))

def box36647_2_gram146 : Tree 11 := .close 23 0x86528542821085a6806581945084865482549154815421548054605285a642658065956486545062605240515041
private theorem box36647_2_gram146_checked : box36647_2_gram146.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram145_left = true :=
  Tree.checkToFrom_close_eq box36647_2_gram146_run (by decide +kernel)

private def box36647_2_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram145_right.bind (run row36647Orientation.signs 8 0xa654a482821082a942a8a98686a5985480545062605285424051821042a885a65084865482548054506260524051821085a681a65084865480545062605285a6508486548054405185a68065865485a686545062605285a686a4619491545062a46542659564605242515041))).map Grid.toRows)
private def box36647_2_gram147_run0 : Option (Grid 11) := box36647_2_gram147_run0Rows.map Grid.ofRows
private theorem box36647_2_gram147_run0_eq : (box36647_2_gram145_right.bind (run row36647Orientation.signs 8 0xa654a482821082a942a8a98686a5985480545062605285424051821042a885a65084865482548054506260524051821085a681a65084865480545062605285a6508486548054405185a68065865485a686545062605285a686a4619491545062a46542659564605242515041)) = box36647_2_gram147_run0 := by decide +kernel

private def box36647_2_gram147_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram147_run0.bind (run row36647Orientation.signs 8 0xa654a482821082a942a8a98686a5985480545062605285424051821042a885a65084865482548054506260524051821085a681a65084865480545062605285a6508486548054405185a68065865485a686545062605285a686a46194))).map Grid.toRows)
private def box36647_2_gram147_run8 : Option (Grid 11) := box36647_2_gram147_run8Rows.map Grid.ofRows
private theorem box36647_2_gram147_run8_eq : (box36647_2_gram147_run0.bind (run row36647Orientation.signs 8 0xa654a482821082a942a8a98686a5985480545062605285424051821042a885a65084865482548054506260524051821085a681a65084865480545062605285a6508486548054405185a68065865485a686545062605285a686a46194)) = box36647_2_gram147_run8 := by decide +kernel

private def box36647_2_gram147_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram147_run8.bind (run row36647Orientation.signs 8 0xa654a482821082a942a8a98686a5985480545062605285424051821042a885a65084865482548054506260524051821085a681a65084865480545062605285a6508486548054405185a68065))).map Grid.toRows)
private def box36647_2_gram147_run16 : Option (Grid 11) := box36647_2_gram147_run16Rows.map Grid.ofRows
private theorem box36647_2_gram147_run16_eq : (box36647_2_gram147_run8.bind (run row36647Orientation.signs 8 0xa654a482821082a942a8a98686a5985480545062605285424051821042a885a65084865482548054506260524051821085a681a65084865480545062605285a6508486548054405185a68065)) = box36647_2_gram147_run16 := by decide +kernel

private def box36647_2_gram147_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram147_run16.bind (run row36647Orientation.signs 8 0xa654a482821082a942a8a98686a5985480545062605285424051821042a885a65084865482548054506260524051821085a681a65084865480545062))).map Grid.toRows)
private def box36647_2_gram147_run24 : Option (Grid 11) := box36647_2_gram147_run24Rows.map Grid.ofRows
private theorem box36647_2_gram147_run24_eq : (box36647_2_gram147_run16.bind (run row36647Orientation.signs 8 0xa654a482821082a942a8a98686a5985480545062605285424051821042a885a65084865482548054506260524051821085a681a65084865480545062)) = box36647_2_gram147_run24 := by decide +kernel

private def box36647_2_gram147_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram147_run24.bind (run row36647Orientation.signs 8 0xa654a482821082a942a8a98686a5985480545062605285424051821042a885a6508486548254805450626052))).map Grid.toRows)
private def box36647_2_gram147_run32 : Option (Grid 11) := box36647_2_gram147_run32Rows.map Grid.ofRows
private theorem box36647_2_gram147_run32_eq : (box36647_2_gram147_run24.bind (run row36647Orientation.signs 8 0xa654a482821082a942a8a98686a5985480545062605285424051821042a885a6508486548254805450626052)) = box36647_2_gram147_run32 := by decide +kernel

private def box36647_2_gram147_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram147_run32.bind (run row36647Orientation.signs 8 0xa654a482821082a942a8a98686a59854805450626052854240518210))).map Grid.toRows)
private def box36647_2_gram147_run40 : Option (Grid 11) := box36647_2_gram147_run40Rows.map Grid.ofRows
private theorem box36647_2_gram147_run40_eq : (box36647_2_gram147_run32.bind (run row36647Orientation.signs 8 0xa654a482821082a942a8a98686a59854805450626052854240518210)) = box36647_2_gram147_run40 := by decide +kernel

private def box36647_2_gram147_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram147_run40.bind (run row36647Orientation.signs 6 0xa654a482821082a942a8a986))).map Grid.toRows)
private def box36647_2_gram147_run48 : Option (Grid 11) := box36647_2_gram147_run48Rows.map Grid.ofRows
private theorem box36647_2_gram147_run48_eq : (box36647_2_gram147_run40.bind (run row36647Orientation.signs 6 0xa654a482821082a942a8a986)) = box36647_2_gram147_run48 := by decide +kernel

private theorem box36647_2_gram147_run : box36647_2_gram145_right.bind (run row36647Orientation.signs 54 0xa654a482821082a942a8a98686a5985480545062605285424051821042a885a65084865482548054506260524051821085a681a65084865480545062605285a6508486548054405185a68065865485a686545062605285a686a4619491545062a46542659564605242515041) = box36647_2_gram147_run48 :=
  run_from_eq row36647Orientation.signs 8 46 0xa654a482821082a942a8a98686a5985480545062605285424051821042a885a65084865482548054506260524051821085a681a65084865480545062605285a6508486548054405185a68065865485a686545062605285a686a4619491545062a46542659564605242515041 box36647_2_gram147_run0_eq (run_from_eq row36647Orientation.signs 8 38 0xa654a482821082a942a8a98686a5985480545062605285424051821042a885a65084865482548054506260524051821085a681a65084865480545062605285a6508486548054405185a68065865485a686545062605285a686a46194 box36647_2_gram147_run8_eq (run_from_eq row36647Orientation.signs 8 30 0xa654a482821082a942a8a98686a5985480545062605285424051821042a885a65084865482548054506260524051821085a681a65084865480545062605285a6508486548054405185a68065 box36647_2_gram147_run16_eq (run_from_eq row36647Orientation.signs 8 22 0xa654a482821082a942a8a98686a5985480545062605285424051821042a885a65084865482548054506260524051821085a681a65084865480545062 box36647_2_gram147_run24_eq (run_from_eq row36647Orientation.signs 8 14 0xa654a482821082a942a8a98686a5985480545062605285424051821042a885a6508486548254805450626052 box36647_2_gram147_run32_eq (run_from_eq row36647Orientation.signs 8 6 0xa654a482821082a942a8a98686a59854805450626052854240518210 box36647_2_gram147_run40_eq (box36647_2_gram147_run48_eq))))))

def box36647_2_gram147 : Tree 11 := .close 54 0xa654a482821082a942a8a98686a5985480545062605285424051821042a885a65084865482548054506260524051821085a681a65084865480545062605285a6508486548054405185a68065865485a686545062605285a686a4619491545062a46542659564605242515041
private theorem box36647_2_gram147_checked : box36647_2_gram147.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram145_right = true :=
  Tree.checkToFrom_close_eq box36647_2_gram147_run (by decide +kernel)

def box36647_2_gram145 : Tree 11 := .split 8 0x85a6927676a586a4a75221a5a465a265 4 5 (1835086027362) box36647_2_gram146 box36647_2_gram147
private theorem box36647_2_gram145_checked : box36647_2_gram145.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram143_right = true :=
  Tree.checkToFrom_split_eq box36647_2_gram145_run box36647_2_gram145_left_eq box36647_2_gram145_right_eq box36647_2_gram146_checked box36647_2_gram147_checked

def box36647_2_gram143 : Tree 11 := .split 3 0x82a686946194 5 6 (156772880508141) box36647_2_gram144 box36647_2_gram145
private theorem box36647_2_gram143_checked : box36647_2_gram143.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram142_left = true :=
  Tree.checkToFrom_split_eq box36647_2_gram143_run box36647_2_gram143_left_eq box36647_2_gram143_right_eq box36647_2_gram144_checked box36647_2_gram145_checked

private def box36647_2_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram142_right.bind (run row36647Orientation.signs 3 0x82a6a4654265))).map Grid.toRows)
private def box36647_2_gram148_run0 : Option (Grid 11) := box36647_2_gram148_run0Rows.map Grid.ofRows
private theorem box36647_2_gram148_run0_eq : (box36647_2_gram142_right.bind (run row36647Orientation.signs 3 0x82a6a4654265)) = box36647_2_gram148_run0 := by decide +kernel

private theorem box36647_2_gram148_run : box36647_2_gram142_right.bind (run row36647Orientation.signs 3 0x82a6a4654265) = box36647_2_gram148_run0 :=
  box36647_2_gram148_run0_eq

private def box36647_2_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram148_run0 0 0 4 6 (-156772880508143) false).map Grid.toRows)
private def box36647_2_gram148_left : Option (Grid 11) := box36647_2_gram148_leftRows.map Grid.ofRows
private theorem box36647_2_gram148_left_eq : splitChild? row36647Orientation.signs box36647_2_gram148_run0 0 0 4 6 (-156772880508143) false = box36647_2_gram148_left := by decide +kernel

private def box36647_2_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram148_run0 0 0 4 6 (-156772880508143) true).map Grid.toRows)
private def box36647_2_gram148_right : Option (Grid 11) := box36647_2_gram148_rightRows.map Grid.ofRows
private theorem box36647_2_gram148_right_eq : splitChild? row36647Orientation.signs box36647_2_gram148_run0 0 0 4 6 (-156772880508143) true = box36647_2_gram148_right := by decide +kernel

private def box36647_2_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram148_left.bind (run row36647Orientation.signs 8 0x80548061405185a681a680658654605285a6865450626052506185a6819491648654615285a62165619491648654615285a621658654615282a985a621a66194a96485648654915485a6a46586a4869498649564))).map Grid.toRows)
private def box36647_2_gram149_run0 : Option (Grid 11) := box36647_2_gram149_run0Rows.map Grid.ofRows
private theorem box36647_2_gram149_run0_eq : (box36647_2_gram148_left.bind (run row36647Orientation.signs 8 0x80548061405185a681a680658654605285a6865450626052506185a6819491648654615285a62165619491648654615285a621658654615282a985a621a66194a96485648654915485a6a46586a4869498649564)) = box36647_2_gram149_run0 := by decide +kernel

private def box36647_2_gram149_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram149_run0.bind (run row36647Orientation.signs 8 0x80548061405185a681a680658654605285a6865450626052506185a6819491648654615285a62165619491648654615285a621658654615282a985a621a66194a9648564))).map Grid.toRows)
private def box36647_2_gram149_run8 : Option (Grid 11) := box36647_2_gram149_run8Rows.map Grid.ofRows
private theorem box36647_2_gram149_run8_eq : (box36647_2_gram149_run0.bind (run row36647Orientation.signs 8 0x80548061405185a681a680658654605285a6865450626052506185a6819491648654615285a62165619491648654615285a621658654615282a985a621a66194a9648564)) = box36647_2_gram149_run8 := by decide +kernel

private def box36647_2_gram149_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram149_run8.bind (run row36647Orientation.signs 8 0x80548061405185a681a680658654605285a6865450626052506185a6819491648654615285a62165619491648654615285a62165))).map Grid.toRows)
private def box36647_2_gram149_run16 : Option (Grid 11) := box36647_2_gram149_run16Rows.map Grid.ofRows
private theorem box36647_2_gram149_run16_eq : (box36647_2_gram149_run8.bind (run row36647Orientation.signs 8 0x80548061405185a681a680658654605285a6865450626052506185a6819491648654615285a62165619491648654615285a62165)) = box36647_2_gram149_run16 := by decide +kernel

private def box36647_2_gram149_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram149_run16.bind (run row36647Orientation.signs 8 0x80548061405185a681a680658654605285a6865450626052506185a68194916486546152))).map Grid.toRows)
private def box36647_2_gram149_run24 : Option (Grid 11) := box36647_2_gram149_run24Rows.map Grid.ofRows
private theorem box36647_2_gram149_run24_eq : (box36647_2_gram149_run16.bind (run row36647Orientation.signs 8 0x80548061405185a681a680658654605285a6865450626052506185a68194916486546152)) = box36647_2_gram149_run24 := by decide +kernel

private def box36647_2_gram149_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram149_run24.bind (run row36647Orientation.signs 8 0x80548061405185a681a680658654605285a68654))).map Grid.toRows)
private def box36647_2_gram149_run32 : Option (Grid 11) := box36647_2_gram149_run32Rows.map Grid.ofRows
private theorem box36647_2_gram149_run32_eq : (box36647_2_gram149_run24.bind (run row36647Orientation.signs 8 0x80548061405185a681a680658654605285a68654)) = box36647_2_gram149_run32 := by decide +kernel

private def box36647_2_gram149_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram149_run32.bind (run row36647Orientation.signs 2 0x80548061))).map Grid.toRows)
private def box36647_2_gram149_run40 : Option (Grid 11) := box36647_2_gram149_run40Rows.map Grid.ofRows
private theorem box36647_2_gram149_run40_eq : (box36647_2_gram149_run32.bind (run row36647Orientation.signs 2 0x80548061)) = box36647_2_gram149_run40 := by decide +kernel

private theorem box36647_2_gram149_run : box36647_2_gram148_left.bind (run row36647Orientation.signs 42 0x80548061405185a681a680658654605285a6865450626052506185a6819491648654615285a62165619491648654615285a621658654615282a985a621a66194a96485648654915485a6a46586a4869498649564) = box36647_2_gram149_run40 :=
  run_from_eq row36647Orientation.signs 8 34 0x80548061405185a681a680658654605285a6865450626052506185a6819491648654615285a62165619491648654615285a621658654615282a985a621a66194a96485648654915485a6a46586a4869498649564 box36647_2_gram149_run0_eq (run_from_eq row36647Orientation.signs 8 26 0x80548061405185a681a680658654605285a6865450626052506185a6819491648654615285a62165619491648654615285a621658654615282a985a621a66194a9648564 box36647_2_gram149_run8_eq (run_from_eq row36647Orientation.signs 8 18 0x80548061405185a681a680658654605285a6865450626052506185a6819491648654615285a62165619491648654615285a62165 box36647_2_gram149_run16_eq (run_from_eq row36647Orientation.signs 8 10 0x80548061405185a681a680658654605285a6865450626052506185a68194916486546152 box36647_2_gram149_run24_eq (run_from_eq row36647Orientation.signs 8 2 0x80548061405185a681a680658654605285a68654 box36647_2_gram149_run32_eq (box36647_2_gram149_run40_eq)))))

private def box36647_2_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram149_run40 0 0 5 6 (156772880508141) false).map Grid.toRows)
private def box36647_2_gram149_left : Option (Grid 11) := box36647_2_gram149_leftRows.map Grid.ofRows
private theorem box36647_2_gram149_left_eq : splitChild? row36647Orientation.signs box36647_2_gram149_run40 0 0 5 6 (156772880508141) false = box36647_2_gram149_left := by decide +kernel

private def box36647_2_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram149_run40 0 0 5 6 (156772880508141) true).map Grid.toRows)
private def box36647_2_gram149_right : Option (Grid 11) := box36647_2_gram149_rightRows.map Grid.ofRows
private theorem box36647_2_gram149_right_eq : splitChild? row36647Orientation.signs box36647_2_gram149_run40 0 0 5 6 (156772880508141) true = box36647_2_gram149_right := by decide +kernel

private def box36647_2_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram149_left.bind (run row36647Orientation.signs 8 0x802121808120821082a6a265806581949164865461526052854250618210))).map Grid.toRows)
private def box36647_2_gram150_run0 : Option (Grid 11) := box36647_2_gram150_run0Rows.map Grid.ofRows
private theorem box36647_2_gram150_run0_eq : (box36647_2_gram149_left.bind (run row36647Orientation.signs 8 0x802121808120821082a6a265806581949164865461526052854250618210)) = box36647_2_gram150_run0 := by decide +kernel

private def box36647_2_gram150_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram150_run0.bind (run row36647Orientation.signs 7 0x802121808120821082a6a2658065))).map Grid.toRows)
private def box36647_2_gram150_run8 : Option (Grid 11) := box36647_2_gram150_run8Rows.map Grid.ofRows
private theorem box36647_2_gram150_run8_eq : (box36647_2_gram150_run0.bind (run row36647Orientation.signs 7 0x802121808120821082a6a2658065)) = box36647_2_gram150_run8 := by decide +kernel

private theorem box36647_2_gram150_run : box36647_2_gram149_left.bind (run row36647Orientation.signs 15 0x802121808120821082a6a265806581949164865461526052854250618210) = box36647_2_gram150_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x802121808120821082a6a265806581949164865461526052854250618210 box36647_2_gram150_run0_eq (box36647_2_gram150_run8_eq)

def box36647_2_gram150 : Tree 11 := .close 15 0x802121808120821082a6a265806581949164865461526052854250618210
private theorem box36647_2_gram150_checked : box36647_2_gram150.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram149_left = true :=
  Tree.checkToFrom_close_eq box36647_2_gram150_run (by decide +kernel)

private def box36647_2_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram149_right.bind (run row36647Orientation.signs 8 0x82418120821082a942a882a681a69286a265216580659854865450626052854250618210))).map Grid.toRows)
private def box36647_2_gram151_run0 : Option (Grid 11) := box36647_2_gram151_run0Rows.map Grid.ofRows
private theorem box36647_2_gram151_run0_eq : (box36647_2_gram149_right.bind (run row36647Orientation.signs 8 0x82418120821082a942a882a681a69286a265216580659854865450626052854250618210)) = box36647_2_gram151_run0 := by decide +kernel

private def box36647_2_gram151_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram151_run0.bind (run row36647Orientation.signs 8 0x82418120821082a942a882a681a69286a2652165))).map Grid.toRows)
private def box36647_2_gram151_run8 : Option (Grid 11) := box36647_2_gram151_run8Rows.map Grid.ofRows
private theorem box36647_2_gram151_run8_eq : (box36647_2_gram151_run0.bind (run row36647Orientation.signs 8 0x82418120821082a942a882a681a69286a2652165)) = box36647_2_gram151_run8 := by decide +kernel

private def box36647_2_gram151_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram151_run8.bind (run row36647Orientation.signs 2 0x82418120))).map Grid.toRows)
private def box36647_2_gram151_run16 : Option (Grid 11) := box36647_2_gram151_run16Rows.map Grid.ofRows
private theorem box36647_2_gram151_run16_eq : (box36647_2_gram151_run8.bind (run row36647Orientation.signs 2 0x82418120)) = box36647_2_gram151_run16 := by decide +kernel

private theorem box36647_2_gram151_run : box36647_2_gram149_right.bind (run row36647Orientation.signs 18 0x82418120821082a942a882a681a69286a265216580659854865450626052854250618210) = box36647_2_gram151_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x82418120821082a942a882a681a69286a265216580659854865450626052854250618210 box36647_2_gram151_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x82418120821082a942a882a681a69286a2652165 box36647_2_gram151_run8_eq (box36647_2_gram151_run16_eq))

def box36647_2_gram151 : Tree 11 := .close 18 0x82418120821082a942a882a681a69286a265216580659854865450626052854250618210
private theorem box36647_2_gram151_checked : box36647_2_gram151.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram149_right = true :=
  Tree.checkToFrom_close_eq box36647_2_gram151_run (by decide +kernel)

def box36647_2_gram149 : Tree 11 := .split 42 0x80548061405185a681a680658654605285a6865450626052506185a6819491648654615285a62165619491648654615285a621658654615282a985a621a66194a96485648654915485a6a46586a4869498649564 5 6 (156772880508141) box36647_2_gram150 box36647_2_gram151
private theorem box36647_2_gram149_checked : box36647_2_gram149.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram148_left = true :=
  Tree.checkToFrom_split_eq box36647_2_gram149_run box36647_2_gram149_left_eq box36647_2_gram149_right_eq box36647_2_gram150_checked box36647_2_gram151_checked

private def box36647_2_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram148_right.bind (run row36647Orientation.signs 8 0xa29892868273872082a9708387929286821080619864605286a150613210819491646152312081a921656194a96498649164615221a6a46586a46194))).map Grid.toRows)
private def box36647_2_gram152_run0 : Option (Grid 11) := box36647_2_gram152_run0Rows.map Grid.ofRows
private theorem box36647_2_gram152_run0_eq : (box36647_2_gram148_right.bind (run row36647Orientation.signs 8 0xa29892868273872082a9708387929286821080619864605286a150613210819491646152312081a921656194a96498649164615221a6a46586a46194)) = box36647_2_gram152_run0 := by decide +kernel

private def box36647_2_gram152_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram152_run0.bind (run row36647Orientation.signs 8 0xa29892868273872082a9708387929286821080619864605286a150613210819491646152312081a921656194))).map Grid.toRows)
private def box36647_2_gram152_run8 : Option (Grid 11) := box36647_2_gram152_run8Rows.map Grid.ofRows
private theorem box36647_2_gram152_run8_eq : (box36647_2_gram152_run0.bind (run row36647Orientation.signs 8 0xa29892868273872082a9708387929286821080619864605286a150613210819491646152312081a921656194)) = box36647_2_gram152_run8 := by decide +kernel

private def box36647_2_gram152_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram152_run8.bind (run row36647Orientation.signs 8 0xa29892868273872082a9708387929286821080619864605286a15061))).map Grid.toRows)
private def box36647_2_gram152_run16 : Option (Grid 11) := box36647_2_gram152_run16Rows.map Grid.ofRows
private theorem box36647_2_gram152_run16_eq : (box36647_2_gram152_run8.bind (run row36647Orientation.signs 8 0xa29892868273872082a9708387929286821080619864605286a15061)) = box36647_2_gram152_run16 := by decide +kernel

private def box36647_2_gram152_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram152_run16.bind (run row36647Orientation.signs 6 0xa29892868273872082a97083))).map Grid.toRows)
private def box36647_2_gram152_run24 : Option (Grid 11) := box36647_2_gram152_run24Rows.map Grid.ofRows
private theorem box36647_2_gram152_run24_eq : (box36647_2_gram152_run16.bind (run row36647Orientation.signs 6 0xa29892868273872082a97083)) = box36647_2_gram152_run24 := by decide +kernel

private theorem box36647_2_gram152_run : box36647_2_gram148_right.bind (run row36647Orientation.signs 30 0xa29892868273872082a9708387929286821080619864605286a150613210819491646152312081a921656194a96498649164615221a6a46586a46194) = box36647_2_gram152_run24 :=
  run_from_eq row36647Orientation.signs 8 22 0xa29892868273872082a9708387929286821080619864605286a150613210819491646152312081a921656194a96498649164615221a6a46586a46194 box36647_2_gram152_run0_eq (run_from_eq row36647Orientation.signs 8 14 0xa29892868273872082a9708387929286821080619864605286a150613210819491646152312081a921656194 box36647_2_gram152_run8_eq (run_from_eq row36647Orientation.signs 8 6 0xa29892868273872082a9708387929286821080619864605286a15061 box36647_2_gram152_run16_eq (box36647_2_gram152_run24_eq)))

def box36647_2_gram152 : Tree 11 := .close 30 0xa29892868273872082a9708387929286821080619864605286a150613210819491646152312081a921656194a96498649164615221a6a46586a46194
private theorem box36647_2_gram152_checked : box36647_2_gram152.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram148_right = true :=
  Tree.checkToFrom_close_eq box36647_2_gram152_run (by decide +kernel)

def box36647_2_gram148 : Tree 11 := .split 3 0x82a6a4654265 4 6 (-156772880508143) box36647_2_gram149 box36647_2_gram152
private theorem box36647_2_gram148_checked : box36647_2_gram148.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram142_right = true :=
  Tree.checkToFrom_split_eq box36647_2_gram148_run box36647_2_gram148_left_eq box36647_2_gram148_right_eq box36647_2_gram149_checked box36647_2_gram152_checked

def box36647_2_gram142 : Tree 11 := .split 4 0x42a69154a4514251 4 6 (-169684363381541) box36647_2_gram143 box36647_2_gram148
private theorem box36647_2_gram142_checked : box36647_2_gram142.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram141_left = true :=
  Tree.checkToFrom_split_eq box36647_2_gram142_run box36647_2_gram142_left_eq box36647_2_gram142_right_eq box36647_2_gram143_checked box36647_2_gram148_checked

private theorem box36647_2_gram153_run : box36647_2_gram141_right.bind (run row36647Orientation.signs 0 0x0) = box36647_2_gram141_right :=
  run_from_zero row36647Orientation.signs 0 box36647_2_gram141_right

private def box36647_2_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram141_right 0 0 4 6 (-169684363381541) false).map Grid.toRows)
private def box36647_2_gram153_left : Option (Grid 11) := box36647_2_gram153_leftRows.map Grid.ofRows
private theorem box36647_2_gram153_left_eq : splitChild? row36647Orientation.signs box36647_2_gram141_right 0 0 4 6 (-169684363381541) false = box36647_2_gram153_left := by decide +kernel

private def box36647_2_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram141_right 0 0 4 6 (-169684363381541) true).map Grid.toRows)
private def box36647_2_gram153_right : Option (Grid 11) := box36647_2_gram153_rightRows.map Grid.ofRows
private theorem box36647_2_gram153_right_eq : splitChild? row36647Orientation.signs box36647_2_gram141_right 0 0 4 6 (-169684363381541) true = box36647_2_gram153_right := by decide +kernel

private def box36647_2_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram153_left.bind (run row36647Orientation.signs 5 0xa96482a6a49686949864))).map Grid.toRows)
private def box36647_2_gram154_run0 : Option (Grid 11) := box36647_2_gram154_run0Rows.map Grid.ofRows
private theorem box36647_2_gram154_run0_eq : (box36647_2_gram153_left.bind (run row36647Orientation.signs 5 0xa96482a6a49686949864)) = box36647_2_gram154_run0 := by decide +kernel

private theorem box36647_2_gram154_run : box36647_2_gram153_left.bind (run row36647Orientation.signs 5 0xa96482a6a49686949864) = box36647_2_gram154_run0 :=
  box36647_2_gram154_run0_eq

private def box36647_2_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram154_run0 0 0 4 5 (27658051774158) false).map Grid.toRows)
private def box36647_2_gram154_left : Option (Grid 11) := box36647_2_gram154_leftRows.map Grid.ofRows
private theorem box36647_2_gram154_left_eq : splitChild? row36647Orientation.signs box36647_2_gram154_run0 0 0 4 5 (27658051774158) false = box36647_2_gram154_left := by decide +kernel

private def box36647_2_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram154_run0 0 0 4 5 (27658051774158) true).map Grid.toRows)
private def box36647_2_gram154_right : Option (Grid 11) := box36647_2_gram154_rightRows.map Grid.ofRows
private theorem box36647_2_gram154_right_eq : splitChild? row36647Orientation.signs box36647_2_gram154_run0 0 0 4 5 (27658051774158) true = box36647_2_gram154_right := by decide +kernel

private def box36647_2_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram154_left.bind (run row36647Orientation.signs 3 0x619491549564))).map Grid.toRows)
private def box36647_2_gram155_run0 : Option (Grid 11) := box36647_2_gram155_run0Rows.map Grid.ofRows
private theorem box36647_2_gram155_run0_eq : (box36647_2_gram154_left.bind (run row36647Orientation.signs 3 0x619491549564)) = box36647_2_gram155_run0 := by decide +kernel

private theorem box36647_2_gram155_run : box36647_2_gram154_left.bind (run row36647Orientation.signs 3 0x619491549564) = box36647_2_gram155_run0 :=
  box36647_2_gram155_run0_eq

private def box36647_2_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram155_run0 0 0 5 6 (156772880508141) false).map Grid.toRows)
private def box36647_2_gram155_left : Option (Grid 11) := box36647_2_gram155_leftRows.map Grid.ofRows
private theorem box36647_2_gram155_left_eq : splitChild? row36647Orientation.signs box36647_2_gram155_run0 0 0 5 6 (156772880508141) false = box36647_2_gram155_left := by decide +kernel

private def box36647_2_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram155_run0 0 0 5 6 (156772880508141) true).map Grid.toRows)
private def box36647_2_gram155_right : Option (Grid 11) := box36647_2_gram155_rightRows.map Grid.ofRows
private theorem box36647_2_gram155_right_eq : splitChild? row36647Orientation.signs box36647_2_gram155_run0 0 0 5 6 (156772880508141) true = box36647_2_gram155_right := by decide +kernel

private def box36647_2_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram155_left.bind (run row36647Orientation.signs 8 0x40a84081a0618041a0218120821082a981a6a1658065a9649854865461546152605250614051502185a68694619495648654215464526152a05285a64265216586a46152425121a642a5a465a265))).map Grid.toRows)
private def box36647_2_gram156_run0 : Option (Grid 11) := box36647_2_gram156_run0Rows.map Grid.ofRows
private theorem box36647_2_gram156_run0_eq : (box36647_2_gram155_left.bind (run row36647Orientation.signs 8 0x40a84081a0618041a0218120821082a981a6a1658065a9649854865461546152605250614051502185a68694619495648654215464526152a05285a64265216586a46152425121a642a5a465a265)) = box36647_2_gram156_run0 := by decide +kernel

private def box36647_2_gram156_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram156_run0.bind (run row36647Orientation.signs 8 0x40a84081a0618041a0218120821082a981a6a1658065a9649854865461546152605250614051502185a68694619495648654215464526152a05285a64265))).map Grid.toRows)
private def box36647_2_gram156_run8 : Option (Grid 11) := box36647_2_gram156_run8Rows.map Grid.ofRows
private theorem box36647_2_gram156_run8_eq : (box36647_2_gram156_run0.bind (run row36647Orientation.signs 8 0x40a84081a0618041a0218120821082a981a6a1658065a9649854865461546152605250614051502185a68694619495648654215464526152a05285a64265)) = box36647_2_gram156_run8 := by decide +kernel

private def box36647_2_gram156_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram156_run8.bind (run row36647Orientation.signs 8 0x40a84081a0618041a0218120821082a981a6a1658065a9649854865461546152605250614051502185a686946194))).map Grid.toRows)
private def box36647_2_gram156_run16 : Option (Grid 11) := box36647_2_gram156_run16Rows.map Grid.ofRows
private theorem box36647_2_gram156_run16_eq : (box36647_2_gram156_run8.bind (run row36647Orientation.signs 8 0x40a84081a0618041a0218120821082a981a6a1658065a9649854865461546152605250614051502185a686946194)) = box36647_2_gram156_run16 := by decide +kernel

private def box36647_2_gram156_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram156_run16.bind (run row36647Orientation.signs 8 0x40a84081a0618041a0218120821082a981a6a1658065a964985486546154))).map Grid.toRows)
private def box36647_2_gram156_run24 : Option (Grid 11) := box36647_2_gram156_run24Rows.map Grid.ofRows
private theorem box36647_2_gram156_run24_eq : (box36647_2_gram156_run16.bind (run row36647Orientation.signs 8 0x40a84081a0618041a0218120821082a981a6a1658065a964985486546154)) = box36647_2_gram156_run24 := by decide +kernel

private def box36647_2_gram156_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram156_run24.bind (run row36647Orientation.signs 7 0x40a84081a0618041a02181208210))).map Grid.toRows)
private def box36647_2_gram156_run32 : Option (Grid 11) := box36647_2_gram156_run32Rows.map Grid.ofRows
private theorem box36647_2_gram156_run32_eq : (box36647_2_gram156_run24.bind (run row36647Orientation.signs 7 0x40a84081a0618041a02181208210)) = box36647_2_gram156_run32 := by decide +kernel

private theorem box36647_2_gram156_run : box36647_2_gram155_left.bind (run row36647Orientation.signs 39 0x40a84081a0618041a0218120821082a981a6a1658065a9649854865461546152605250614051502185a68694619495648654215464526152a05285a64265216586a46152425121a642a5a465a265) = box36647_2_gram156_run32 :=
  run_from_eq row36647Orientation.signs 8 31 0x40a84081a0618041a0218120821082a981a6a1658065a9649854865461546152605250614051502185a68694619495648654215464526152a05285a64265216586a46152425121a642a5a465a265 box36647_2_gram156_run0_eq (run_from_eq row36647Orientation.signs 8 23 0x40a84081a0618041a0218120821082a981a6a1658065a9649854865461546152605250614051502185a68694619495648654215464526152a05285a64265 box36647_2_gram156_run8_eq (run_from_eq row36647Orientation.signs 8 15 0x40a84081a0618041a0218120821082a981a6a1658065a9649854865461546152605250614051502185a686946194 box36647_2_gram156_run16_eq (run_from_eq row36647Orientation.signs 8 7 0x40a84081a0618041a0218120821082a981a6a1658065a964985486546154 box36647_2_gram156_run24_eq (box36647_2_gram156_run32_eq))))

def box36647_2_gram156 : Tree 11 := .close 39 0x40a84081a0618041a0218120821082a981a6a1658065a9649854865461546152605250614051502185a68694619495648654215464526152a05285a64265216586a46152425121a642a5a465a265
private theorem box36647_2_gram156_checked : box36647_2_gram156.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram155_left = true :=
  Tree.checkToFrom_close_eq box36647_2_gram156_run (by decide +kernel)

private def box36647_2_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram155_right.bind (run row36647Orientation.signs 8 0x21a66194915495629254956292549562925495629254956292544265a49292a1a961425121a64296927676a561949154a752615292a621a5a2659564))).map Grid.toRows)
private def box36647_2_gram157_run0 : Option (Grid 11) := box36647_2_gram157_run0Rows.map Grid.ofRows
private theorem box36647_2_gram157_run0_eq : (box36647_2_gram155_right.bind (run row36647Orientation.signs 8 0x21a66194915495629254956292549562925495629254956292544265a49292a1a961425121a64296927676a561949154a752615292a621a5a2659564)) = box36647_2_gram157_run0 := by decide +kernel

private def box36647_2_gram157_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram157_run0.bind (run row36647Orientation.signs 8 0x21a66194915495629254956292549562925495629254956292544265a49292a1a961425121a64296927676a5))).map Grid.toRows)
private def box36647_2_gram157_run8 : Option (Grid 11) := box36647_2_gram157_run8Rows.map Grid.ofRows
private theorem box36647_2_gram157_run8_eq : (box36647_2_gram157_run0.bind (run row36647Orientation.signs 8 0x21a66194915495629254956292549562925495629254956292544265a49292a1a961425121a64296927676a5)) = box36647_2_gram157_run8 := by decide +kernel

private def box36647_2_gram157_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram157_run8.bind (run row36647Orientation.signs 8 0x21a66194915495629254956292549562925495629254956292544265))).map Grid.toRows)
private def box36647_2_gram157_run16 : Option (Grid 11) := box36647_2_gram157_run16Rows.map Grid.ofRows
private theorem box36647_2_gram157_run16_eq : (box36647_2_gram157_run8.bind (run row36647Orientation.signs 8 0x21a66194915495629254956292549562925495629254956292544265)) = box36647_2_gram157_run16 := by decide +kernel

private def box36647_2_gram157_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram157_run16.bind (run row36647Orientation.signs 6 0x21a661949154956292549562))).map Grid.toRows)
private def box36647_2_gram157_run24 : Option (Grid 11) := box36647_2_gram157_run24Rows.map Grid.ofRows
private theorem box36647_2_gram157_run24_eq : (box36647_2_gram157_run16.bind (run row36647Orientation.signs 6 0x21a661949154956292549562)) = box36647_2_gram157_run24 := by decide +kernel

private theorem box36647_2_gram157_run : box36647_2_gram155_right.bind (run row36647Orientation.signs 30 0x21a66194915495629254956292549562925495629254956292544265a49292a1a961425121a64296927676a561949154a752615292a621a5a2659564) = box36647_2_gram157_run24 :=
  run_from_eq row36647Orientation.signs 8 22 0x21a66194915495629254956292549562925495629254956292544265a49292a1a961425121a64296927676a561949154a752615292a621a5a2659564 box36647_2_gram157_run0_eq (run_from_eq row36647Orientation.signs 8 14 0x21a66194915495629254956292549562925495629254956292544265a49292a1a961425121a64296927676a5 box36647_2_gram157_run8_eq (run_from_eq row36647Orientation.signs 8 6 0x21a66194915495629254956292549562925495629254956292544265 box36647_2_gram157_run16_eq (box36647_2_gram157_run24_eq)))

private def box36647_2_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram157_run24 0 0 4 6 (-182595846254939) false).map Grid.toRows)
private def box36647_2_gram157_left : Option (Grid 11) := box36647_2_gram157_leftRows.map Grid.ofRows
private theorem box36647_2_gram157_left_eq : splitChild? row36647Orientation.signs box36647_2_gram157_run24 0 0 4 6 (-182595846254939) false = box36647_2_gram157_left := by decide +kernel

private def box36647_2_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram157_run24 0 0 4 6 (-182595846254939) true).map Grid.toRows)
private def box36647_2_gram157_right : Option (Grid 11) := box36647_2_gram157_rightRows.map Grid.ofRows
private theorem box36647_2_gram157_right_eq : splitChild? row36647Orientation.signs box36647_2_gram157_run24 0 0 4 6 (-182595846254939) true = box36647_2_gram157_right := by decide +kernel

private def box36647_2_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram157_left.bind (run row36647Orientation.signs 8 0x40a84085a0845084805440814051a02150218120821085a982a981a9985421548054a961804181a985a6429686a521656194a964985492549154a062405185a6a46586949564506261526052))).map Grid.toRows)
private def box36647_2_gram158_run0 : Option (Grid 11) := box36647_2_gram158_run0Rows.map Grid.ofRows
private theorem box36647_2_gram158_run0_eq : (box36647_2_gram157_left.bind (run row36647Orientation.signs 8 0x40a84085a0845084805440814051a02150218120821085a982a981a9985421548054a961804181a985a6429686a521656194a964985492549154a062405185a6a46586949564506261526052)) = box36647_2_gram158_run0 := by decide +kernel

private def box36647_2_gram158_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram158_run0.bind (run row36647Orientation.signs 8 0x40a84085a0845084805440814051a02150218120821085a982a981a9985421548054a961804181a985a6429686a521656194a964985492549154a062))).map Grid.toRows)
private def box36647_2_gram158_run8 : Option (Grid 11) := box36647_2_gram158_run8Rows.map Grid.ofRows
private theorem box36647_2_gram158_run8_eq : (box36647_2_gram158_run0.bind (run row36647Orientation.signs 8 0x40a84085a0845084805440814051a02150218120821085a982a981a9985421548054a961804181a985a6429686a521656194a964985492549154a062)) = box36647_2_gram158_run8 := by decide +kernel

private def box36647_2_gram158_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram158_run8.bind (run row36647Orientation.signs 8 0x40a84085a0845084805440814051a02150218120821085a982a981a9985421548054a961804181a985a64296))).map Grid.toRows)
private def box36647_2_gram158_run16 : Option (Grid 11) := box36647_2_gram158_run16Rows.map Grid.ofRows
private theorem box36647_2_gram158_run16_eq : (box36647_2_gram158_run8.bind (run row36647Orientation.signs 8 0x40a84085a0845084805440814051a02150218120821085a982a981a9985421548054a961804181a985a64296)) = box36647_2_gram158_run16 := by decide +kernel

private def box36647_2_gram158_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram158_run16.bind (run row36647Orientation.signs 8 0x40a84085a0845084805440814051a02150218120821085a982a981a9))).map Grid.toRows)
private def box36647_2_gram158_run24 : Option (Grid 11) := box36647_2_gram158_run24Rows.map Grid.ofRows
private theorem box36647_2_gram158_run24_eq : (box36647_2_gram158_run16.bind (run row36647Orientation.signs 8 0x40a84085a0845084805440814051a02150218120821085a982a981a9)) = box36647_2_gram158_run24 := by decide +kernel

private def box36647_2_gram158_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram158_run24.bind (run row36647Orientation.signs 6 0x40a84085a084508480544081))).map Grid.toRows)
private def box36647_2_gram158_run32 : Option (Grid 11) := box36647_2_gram158_run32Rows.map Grid.ofRows
private theorem box36647_2_gram158_run32_eq : (box36647_2_gram158_run24.bind (run row36647Orientation.signs 6 0x40a84085a084508480544081)) = box36647_2_gram158_run32 := by decide +kernel

private theorem box36647_2_gram158_run : box36647_2_gram157_left.bind (run row36647Orientation.signs 38 0x40a84085a0845084805440814051a02150218120821085a982a981a9985421548054a961804181a985a6429686a521656194a964985492549154a062405185a6a46586949564506261526052) = box36647_2_gram158_run32 :=
  run_from_eq row36647Orientation.signs 8 30 0x40a84085a0845084805440814051a02150218120821085a982a981a9985421548054a961804181a985a6429686a521656194a964985492549154a062405185a6a46586949564506261526052 box36647_2_gram158_run0_eq (run_from_eq row36647Orientation.signs 8 22 0x40a84085a0845084805440814051a02150218120821085a982a981a9985421548054a961804181a985a6429686a521656194a964985492549154a062 box36647_2_gram158_run8_eq (run_from_eq row36647Orientation.signs 8 14 0x40a84085a0845084805440814051a02150218120821085a982a981a9985421548054a961804181a985a64296 box36647_2_gram158_run16_eq (run_from_eq row36647Orientation.signs 8 6 0x40a84085a0845084805440814051a02150218120821085a982a981a9 box36647_2_gram158_run24_eq (box36647_2_gram158_run32_eq))))

def box36647_2_gram158 : Tree 11 := .close 38 0x40a84085a0845084805440814051a02150218120821085a982a981a9985421548054a961804181a985a6429686a521656194a964985492549154a062405185a6a46586949564506261526052
private theorem box36647_2_gram158_checked : box36647_2_gram158.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram157_left = true :=
  Tree.checkToFrom_close_eq box36647_2_gram158_run (by decide +kernel)

private def box36647_2_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram157_right.bind (run row36647Orientation.signs 8 0x40858065508486548054605240518041502185a981a986a4a964956498542154a462a452645285a6a46542652165619442514051))).map Grid.toRows)
private def box36647_2_gram159_run0 : Option (Grid 11) := box36647_2_gram159_run0Rows.map Grid.ofRows
private theorem box36647_2_gram159_run0_eq : (box36647_2_gram157_right.bind (run row36647Orientation.signs 8 0x40858065508486548054605240518041502185a981a986a4a964956498542154a462a452645285a6a46542652165619442514051)) = box36647_2_gram159_run0 := by decide +kernel

private def box36647_2_gram159_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram159_run0.bind (run row36647Orientation.signs 8 0x40858065508486548054605240518041502185a981a986a4a964956498542154a462a452))).map Grid.toRows)
private def box36647_2_gram159_run8 : Option (Grid 11) := box36647_2_gram159_run8Rows.map Grid.ofRows
private theorem box36647_2_gram159_run8_eq : (box36647_2_gram159_run0.bind (run row36647Orientation.signs 8 0x40858065508486548054605240518041502185a981a986a4a964956498542154a462a452)) = box36647_2_gram159_run8 := by decide +kernel

private def box36647_2_gram159_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram159_run8.bind (run row36647Orientation.signs 8 0x40858065508486548054605240518041502185a9))).map Grid.toRows)
private def box36647_2_gram159_run16 : Option (Grid 11) := box36647_2_gram159_run16Rows.map Grid.ofRows
private theorem box36647_2_gram159_run16_eq : (box36647_2_gram159_run8.bind (run row36647Orientation.signs 8 0x40858065508486548054605240518041502185a9)) = box36647_2_gram159_run16 := by decide +kernel

private def box36647_2_gram159_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram159_run16.bind (run row36647Orientation.signs 2 0x40858065))).map Grid.toRows)
private def box36647_2_gram159_run24 : Option (Grid 11) := box36647_2_gram159_run24Rows.map Grid.ofRows
private theorem box36647_2_gram159_run24_eq : (box36647_2_gram159_run16.bind (run row36647Orientation.signs 2 0x40858065)) = box36647_2_gram159_run24 := by decide +kernel

private theorem box36647_2_gram159_run : box36647_2_gram157_right.bind (run row36647Orientation.signs 26 0x40858065508486548054605240518041502185a981a986a4a964956498542154a462a452645285a6a46542652165619442514051) = box36647_2_gram159_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0x40858065508486548054605240518041502185a981a986a4a964956498542154a462a452645285a6a46542652165619442514051 box36647_2_gram159_run0_eq (run_from_eq row36647Orientation.signs 8 10 0x40858065508486548054605240518041502185a981a986a4a964956498542154a462a452 box36647_2_gram159_run8_eq (run_from_eq row36647Orientation.signs 8 2 0x40858065508486548054605240518041502185a9 box36647_2_gram159_run16_eq (box36647_2_gram159_run24_eq)))

def box36647_2_gram159 : Tree 11 := .close 26 0x40858065508486548054605240518041502185a981a986a4a964956498542154a462a452645285a6a46542652165619442514051
private theorem box36647_2_gram159_checked : box36647_2_gram159.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram157_right = true :=
  Tree.checkToFrom_close_eq box36647_2_gram159_run (by decide +kernel)

def box36647_2_gram157 : Tree 11 := .split 30 0x21a66194915495629254956292549562925495629254956292544265a49292a1a961425121a64296927676a561949154a752615292a621a5a2659564 4 6 (-182595846254939) box36647_2_gram158 box36647_2_gram159
private theorem box36647_2_gram157_checked : box36647_2_gram157.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram155_right = true :=
  Tree.checkToFrom_split_eq box36647_2_gram157_run box36647_2_gram157_left_eq box36647_2_gram157_right_eq box36647_2_gram158_checked box36647_2_gram159_checked

def box36647_2_gram155 : Tree 11 := .split 3 0x619491549564 5 6 (156772880508141) box36647_2_gram156 box36647_2_gram157
private theorem box36647_2_gram155_checked : box36647_2_gram155.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram154_left = true :=
  Tree.checkToFrom_split_eq box36647_2_gram155_run box36647_2_gram155_left_eq box36647_2_gram155_right_eq box36647_2_gram156_checked box36647_2_gram157_checked

private def box36647_2_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram154_right.bind (run row36647Orientation.signs 8 0x925442969254429692a1a9616194915495644251))).map Grid.toRows)
private def box36647_2_gram160_run0 : Option (Grid 11) := box36647_2_gram160_run0Rows.map Grid.ofRows
private theorem box36647_2_gram160_run0_eq : (box36647_2_gram154_right.bind (run row36647Orientation.signs 8 0x925442969254429692a1a9616194915495644251)) = box36647_2_gram160_run0 := by decide +kernel

private def box36647_2_gram160_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram160_run0.bind (run row36647Orientation.signs 2 0x92544296))).map Grid.toRows)
private def box36647_2_gram160_run8 : Option (Grid 11) := box36647_2_gram160_run8Rows.map Grid.ofRows
private theorem box36647_2_gram160_run8_eq : (box36647_2_gram160_run0.bind (run row36647Orientation.signs 2 0x92544296)) = box36647_2_gram160_run8 := by decide +kernel

private theorem box36647_2_gram160_run : box36647_2_gram154_right.bind (run row36647Orientation.signs 10 0x925442969254429692a1a9616194915495644251) = box36647_2_gram160_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x925442969254429692a1a9616194915495644251 box36647_2_gram160_run0_eq (box36647_2_gram160_run8_eq)

private def box36647_2_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram160_run8 0 0 5 6 (156772880508141) false).map Grid.toRows)
private def box36647_2_gram160_left : Option (Grid 11) := box36647_2_gram160_leftRows.map Grid.ofRows
private theorem box36647_2_gram160_left_eq : splitChild? row36647Orientation.signs box36647_2_gram160_run8 0 0 5 6 (156772880508141) false = box36647_2_gram160_left := by decide +kernel

private def box36647_2_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram160_run8 0 0 5 6 (156772880508141) true).map Grid.toRows)
private def box36647_2_gram160_right : Option (Grid 11) := box36647_2_gram160_rightRows.map Grid.ofRows
private theorem box36647_2_gram160_right_eq : splitChild? row36647Orientation.signs box36647_2_gram160_run8 0 0 5 6 (156772880508141) true = box36647_2_gram160_right := by decide +kernel

private def box36647_2_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram160_left.bind (run row36647Orientation.signs 8 0x521050a660a5a0836052a3425061804143a84051a32150213120321081a9a465a45264526152a9613120321098542154a06261529542425185a621a6a2654265))).map Grid.toRows)
private def box36647_2_gram161_run0 : Option (Grid 11) := box36647_2_gram161_run0Rows.map Grid.ofRows
private theorem box36647_2_gram161_run0_eq : (box36647_2_gram160_left.bind (run row36647Orientation.signs 8 0x521050a660a5a0836052a3425061804143a84051a32150213120321081a9a465a45264526152a9613120321098542154a06261529542425185a621a6a2654265)) = box36647_2_gram161_run0 := by decide +kernel

private def box36647_2_gram161_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram161_run0.bind (run row36647Orientation.signs 8 0x521050a660a5a0836052a3425061804143a84051a32150213120321081a9a465a45264526152a9613120321098542154))).map Grid.toRows)
private def box36647_2_gram161_run8 : Option (Grid 11) := box36647_2_gram161_run8Rows.map Grid.ofRows
private theorem box36647_2_gram161_run8_eq : (box36647_2_gram161_run0.bind (run row36647Orientation.signs 8 0x521050a660a5a0836052a3425061804143a84051a32150213120321081a9a465a45264526152a9613120321098542154)) = box36647_2_gram161_run8 := by decide +kernel

private def box36647_2_gram161_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram161_run8.bind (run row36647Orientation.signs 8 0x521050a660a5a0836052a3425061804143a84051a32150213120321081a9a465))).map Grid.toRows)
private def box36647_2_gram161_run16 : Option (Grid 11) := box36647_2_gram161_run16Rows.map Grid.ofRows
private theorem box36647_2_gram161_run16_eq : (box36647_2_gram161_run8.bind (run row36647Orientation.signs 8 0x521050a660a5a0836052a3425061804143a84051a32150213120321081a9a465)) = box36647_2_gram161_run16 := by decide +kernel

private def box36647_2_gram161_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram161_run16.bind (run row36647Orientation.signs 8 0x521050a660a5a0836052a34250618041))).map Grid.toRows)
private def box36647_2_gram161_run24 : Option (Grid 11) := box36647_2_gram161_run24Rows.map Grid.ofRows
private theorem box36647_2_gram161_run24_eq : (box36647_2_gram161_run16.bind (run row36647Orientation.signs 8 0x521050a660a5a0836052a34250618041)) = box36647_2_gram161_run24 := by decide +kernel

private theorem box36647_2_gram161_run : box36647_2_gram160_left.bind (run row36647Orientation.signs 32 0x521050a660a5a0836052a3425061804143a84051a32150213120321081a9a465a45264526152a9613120321098542154a06261529542425185a621a6a2654265) = box36647_2_gram161_run24 :=
  run_from_eq row36647Orientation.signs 8 24 0x521050a660a5a0836052a3425061804143a84051a32150213120321081a9a465a45264526152a9613120321098542154a06261529542425185a621a6a2654265 box36647_2_gram161_run0_eq (run_from_eq row36647Orientation.signs 8 16 0x521050a660a5a0836052a3425061804143a84051a32150213120321081a9a465a45264526152a9613120321098542154 box36647_2_gram161_run8_eq (run_from_eq row36647Orientation.signs 8 8 0x521050a660a5a0836052a3425061804143a84051a32150213120321081a9a465 box36647_2_gram161_run16_eq (box36647_2_gram161_run24_eq)))

def box36647_2_gram161 : Tree 11 := .close 32 0x521050a660a5a0836052a3425061804143a84051a32150213120321081a9a465a45264526152a9613120321098542154a06261529542425185a621a6a2654265
private theorem box36647_2_gram161_checked : box36647_2_gram161.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram160_left = true :=
  Tree.checkToFrom_close_eq box36647_2_gram161_run (by decide +kernel)

private def box36647_2_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram160_right.bind (run row36647Orientation.signs 8 0x542040a842964085508492548054408140518041a021502185a99854815421549562a452a9614051854185a981a94296619498549254915495626152954292a1a96121a985a64296927676a5619492549154a7526152a052a9614251429621a5a26561949564925491549562))).map Grid.toRows)
private def box36647_2_gram162_run0 : Option (Grid 11) := box36647_2_gram162_run0Rows.map Grid.ofRows
private theorem box36647_2_gram162_run0_eq : (box36647_2_gram160_right.bind (run row36647Orientation.signs 8 0x542040a842964085508492548054408140518041a021502185a99854815421549562a452a9614051854185a981a94296619498549254915495626152954292a1a96121a985a64296927676a5619492549154a7526152a052a9614251429621a5a26561949564925491549562)) = box36647_2_gram162_run0 := by decide +kernel

private def box36647_2_gram162_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram162_run0.bind (run row36647Orientation.signs 8 0x542040a842964085508492548054408140518041a021502185a99854815421549562a452a9614051854185a981a94296619498549254915495626152954292a1a96121a985a64296927676a5619492549154a7526152a052a9614251))).map Grid.toRows)
private def box36647_2_gram162_run8 : Option (Grid 11) := box36647_2_gram162_run8Rows.map Grid.ofRows
private theorem box36647_2_gram162_run8_eq : (box36647_2_gram162_run0.bind (run row36647Orientation.signs 8 0x542040a842964085508492548054408140518041a021502185a99854815421549562a452a9614051854185a981a94296619498549254915495626152954292a1a96121a985a64296927676a5619492549154a7526152a052a9614251)) = box36647_2_gram162_run8 := by decide +kernel

private def box36647_2_gram162_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram162_run8.bind (run row36647Orientation.signs 8 0x542040a842964085508492548054408140518041a021502185a99854815421549562a452a9614051854185a981a94296619498549254915495626152954292a1a96121a985a64296927676a5))).map Grid.toRows)
private def box36647_2_gram162_run16 : Option (Grid 11) := box36647_2_gram162_run16Rows.map Grid.ofRows
private theorem box36647_2_gram162_run16_eq : (box36647_2_gram162_run8.bind (run row36647Orientation.signs 8 0x542040a842964085508492548054408140518041a021502185a99854815421549562a452a9614051854185a981a94296619498549254915495626152954292a1a96121a985a64296927676a5)) = box36647_2_gram162_run16 := by decide +kernel

private def box36647_2_gram162_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram162_run16.bind (run row36647Orientation.signs 8 0x542040a842964085508492548054408140518041a021502185a99854815421549562a452a9614051854185a981a94296619498549254915495626152))).map Grid.toRows)
private def box36647_2_gram162_run24 : Option (Grid 11) := box36647_2_gram162_run24Rows.map Grid.ofRows
private theorem box36647_2_gram162_run24_eq : (box36647_2_gram162_run16.bind (run row36647Orientation.signs 8 0x542040a842964085508492548054408140518041a021502185a99854815421549562a452a9614051854185a981a94296619498549254915495626152)) = box36647_2_gram162_run24 := by decide +kernel

private def box36647_2_gram162_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram162_run24.bind (run row36647Orientation.signs 8 0x542040a842964085508492548054408140518041a021502185a99854815421549562a452a9614051854185a9))).map Grid.toRows)
private def box36647_2_gram162_run32 : Option (Grid 11) := box36647_2_gram162_run32Rows.map Grid.ofRows
private theorem box36647_2_gram162_run32_eq : (box36647_2_gram162_run24.bind (run row36647Orientation.signs 8 0x542040a842964085508492548054408140518041a021502185a99854815421549562a452a9614051854185a9)) = box36647_2_gram162_run32 := by decide +kernel

private def box36647_2_gram162_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram162_run32.bind (run row36647Orientation.signs 8 0x542040a842964085508492548054408140518041a021502185a99854))).map Grid.toRows)
private def box36647_2_gram162_run40 : Option (Grid 11) := box36647_2_gram162_run40Rows.map Grid.ofRows
private theorem box36647_2_gram162_run40_eq : (box36647_2_gram162_run32.bind (run row36647Orientation.signs 8 0x542040a842964085508492548054408140518041a021502185a99854)) = box36647_2_gram162_run40 := by decide +kernel

private def box36647_2_gram162_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram162_run40.bind (run row36647Orientation.signs 6 0x542040a84296408550849254))).map Grid.toRows)
private def box36647_2_gram162_run48 : Option (Grid 11) := box36647_2_gram162_run48Rows.map Grid.ofRows
private theorem box36647_2_gram162_run48_eq : (box36647_2_gram162_run40.bind (run row36647Orientation.signs 6 0x542040a84296408550849254)) = box36647_2_gram162_run48 := by decide +kernel

private theorem box36647_2_gram162_run : box36647_2_gram160_right.bind (run row36647Orientation.signs 54 0x542040a842964085508492548054408140518041a021502185a99854815421549562a452a9614051854185a981a94296619498549254915495626152954292a1a96121a985a64296927676a5619492549154a7526152a052a9614251429621a5a26561949564925491549562) = box36647_2_gram162_run48 :=
  run_from_eq row36647Orientation.signs 8 46 0x542040a842964085508492548054408140518041a021502185a99854815421549562a452a9614051854185a981a94296619498549254915495626152954292a1a96121a985a64296927676a5619492549154a7526152a052a9614251429621a5a26561949564925491549562 box36647_2_gram162_run0_eq (run_from_eq row36647Orientation.signs 8 38 0x542040a842964085508492548054408140518041a021502185a99854815421549562a452a9614051854185a981a94296619498549254915495626152954292a1a96121a985a64296927676a5619492549154a7526152a052a9614251 box36647_2_gram162_run8_eq (run_from_eq row36647Orientation.signs 8 30 0x542040a842964085508492548054408140518041a021502185a99854815421549562a452a9614051854185a981a94296619498549254915495626152954292a1a96121a985a64296927676a5 box36647_2_gram162_run16_eq (run_from_eq row36647Orientation.signs 8 22 0x542040a842964085508492548054408140518041a021502185a99854815421549562a452a9614051854185a981a94296619498549254915495626152 box36647_2_gram162_run24_eq (run_from_eq row36647Orientation.signs 8 14 0x542040a842964085508492548054408140518041a021502185a99854815421549562a452a9614051854185a9 box36647_2_gram162_run32_eq (run_from_eq row36647Orientation.signs 8 6 0x542040a842964085508492548054408140518041a021502185a99854 box36647_2_gram162_run40_eq (box36647_2_gram162_run48_eq))))))

def box36647_2_gram162 : Tree 11 := .close 54 0x542040a842964085508492548054408140518041a021502185a99854815421549562a452a9614051854185a981a94296619498549254915495626152954292a1a96121a985a64296927676a5619492549154a7526152a052a9614251429621a5a26561949564925491549562
private theorem box36647_2_gram162_checked : box36647_2_gram162.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram160_right = true :=
  Tree.checkToFrom_close_eq box36647_2_gram162_run (by decide +kernel)

def box36647_2_gram160 : Tree 11 := .split 10 0x925442969254429692a1a9616194915495644251 5 6 (156772880508141) box36647_2_gram161 box36647_2_gram162
private theorem box36647_2_gram160_checked : box36647_2_gram160.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram154_right = true :=
  Tree.checkToFrom_split_eq box36647_2_gram160_run box36647_2_gram160_left_eq box36647_2_gram160_right_eq box36647_2_gram161_checked box36647_2_gram162_checked

def box36647_2_gram154 : Tree 11 := .split 5 0xa96482a6a49686949864 4 5 (27658051774158) box36647_2_gram155 box36647_2_gram160
private theorem box36647_2_gram154_checked : box36647_2_gram154.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram153_left = true :=
  Tree.checkToFrom_split_eq box36647_2_gram154_run box36647_2_gram154_left_eq box36647_2_gram154_right_eq box36647_2_gram155_checked box36647_2_gram160_checked

private def box36647_2_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram153_right.bind (run row36647Orientation.signs 2 0xa9649564))).map Grid.toRows)
private def box36647_2_gram163_run0 : Option (Grid 11) := box36647_2_gram163_run0Rows.map Grid.ofRows
private theorem box36647_2_gram163_run0_eq : (box36647_2_gram153_right.bind (run row36647Orientation.signs 2 0xa9649564)) = box36647_2_gram163_run0 := by decide +kernel

private theorem box36647_2_gram163_run : box36647_2_gram153_right.bind (run row36647Orientation.signs 2 0xa9649564) = box36647_2_gram163_run0 :=
  box36647_2_gram163_run0_eq

private def box36647_2_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram163_run0 0 0 4 5 (27658051774158) false).map Grid.toRows)
private def box36647_2_gram163_left : Option (Grid 11) := box36647_2_gram163_leftRows.map Grid.ofRows
private theorem box36647_2_gram163_left_eq : splitChild? row36647Orientation.signs box36647_2_gram163_run0 0 0 4 5 (27658051774158) false = box36647_2_gram163_left := by decide +kernel

private def box36647_2_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram163_run0 0 0 4 5 (27658051774158) true).map Grid.toRows)
private def box36647_2_gram163_right : Option (Grid 11) := box36647_2_gram163_rightRows.map Grid.ofRows
private theorem box36647_2_gram163_right_eq : splitChild? row36647Orientation.signs box36647_2_gram163_run0 0 0 4 5 (27658051774158) true = box36647_2_gram163_right := by decide +kernel

private def box36647_2_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram163_left.bind (run row36647Orientation.signs 8 0x52646452425142a621a6a46561949154a451))).map Grid.toRows)
private def box36647_2_gram164_run0 : Option (Grid 11) := box36647_2_gram164_run0Rows.map Grid.ofRows
private theorem box36647_2_gram164_run0_eq : (box36647_2_gram163_left.bind (run row36647Orientation.signs 8 0x52646452425142a621a6a46561949154a451)) = box36647_2_gram164_run0 := by decide +kernel

private def box36647_2_gram164_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram164_run0.bind (run row36647Orientation.signs 1 0x5264))).map Grid.toRows)
private def box36647_2_gram164_run8 : Option (Grid 11) := box36647_2_gram164_run8Rows.map Grid.ofRows
private theorem box36647_2_gram164_run8_eq : (box36647_2_gram164_run0.bind (run row36647Orientation.signs 1 0x5264)) = box36647_2_gram164_run8 := by decide +kernel

private theorem box36647_2_gram164_run : box36647_2_gram163_left.bind (run row36647Orientation.signs 9 0x52646452425142a621a6a46561949154a451) = box36647_2_gram164_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x52646452425142a621a6a46561949154a451 box36647_2_gram164_run0_eq (box36647_2_gram164_run8_eq)

def box36647_2_gram164 : Tree 11 := .close 9 0x52646452425142a621a6a46561949154a451
private theorem box36647_2_gram164_checked : box36647_2_gram164.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram163_left = true :=
  Tree.checkToFrom_close_eq box36647_2_gram164_run (by decide +kernel)

private def box36647_2_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram163_right.bind (run row36647Orientation.signs 8 0x526464526542429692a1a96142519154615221a6619495649154))).map Grid.toRows)
private def box36647_2_gram165_run0 : Option (Grid 11) := box36647_2_gram165_run0Rows.map Grid.ofRows
private theorem box36647_2_gram165_run0_eq : (box36647_2_gram163_right.bind (run row36647Orientation.signs 8 0x526464526542429692a1a96142519154615221a6619495649154)) = box36647_2_gram165_run0 := by decide +kernel

private def box36647_2_gram165_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram165_run0.bind (run row36647Orientation.signs 5 0x526464526542429692a1))).map Grid.toRows)
private def box36647_2_gram165_run8 : Option (Grid 11) := box36647_2_gram165_run8Rows.map Grid.ofRows
private theorem box36647_2_gram165_run8_eq : (box36647_2_gram165_run0.bind (run row36647Orientation.signs 5 0x526464526542429692a1)) = box36647_2_gram165_run8 := by decide +kernel

private theorem box36647_2_gram165_run : box36647_2_gram163_right.bind (run row36647Orientation.signs 13 0x526464526542429692a1a96142519154615221a6619495649154) = box36647_2_gram165_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x526464526542429692a1a96142519154615221a6619495649154 box36647_2_gram165_run0_eq (box36647_2_gram165_run8_eq)

def box36647_2_gram165 : Tree 11 := .close 13 0x526464526542429692a1a96142519154615221a6619495649154
private theorem box36647_2_gram165_checked : box36647_2_gram165.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram163_right = true :=
  Tree.checkToFrom_close_eq box36647_2_gram165_run (by decide +kernel)

def box36647_2_gram163 : Tree 11 := .split 2 0xa9649564 4 5 (27658051774158) box36647_2_gram164 box36647_2_gram165
private theorem box36647_2_gram163_checked : box36647_2_gram163.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram153_right = true :=
  Tree.checkToFrom_split_eq box36647_2_gram163_run box36647_2_gram163_left_eq box36647_2_gram163_right_eq box36647_2_gram164_checked box36647_2_gram165_checked

def box36647_2_gram153 : Tree 11 := .split 0 0x0 4 6 (-169684363381541) box36647_2_gram154 box36647_2_gram163
private theorem box36647_2_gram153_checked : box36647_2_gram153.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram141_right = true :=
  Tree.checkToFrom_split_eq box36647_2_gram153_run box36647_2_gram153_left_eq box36647_2_gram153_right_eq box36647_2_gram154_checked box36647_2_gram163_checked

def box36647_2_gram141 : Tree 11 := .split 3 0x615221a5a265 4 5 (14746568900760) box36647_2_gram142 box36647_2_gram153
theorem box36647_2_gram141_checked : box36647_2_gram141.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram140_left = true :=
  Tree.checkToFrom_split_eq box36647_2_gram141_run box36647_2_gram141_left_eq box36647_2_gram141_right_eq box36647_2_gram142_checked box36647_2_gram153_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
