module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box17.Bounds

/-! # Gram checks for row 19941 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_17_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram114_left.bind (run row19941Orientation.signs 1 0xb652))).map Grid.toRows)
private def box19941_17_gram115_run0 : Option (Grid 12) := box19941_17_gram115_run0Rows.map Grid.ofRows
private theorem box19941_17_gram115_run0_eq : (box19941_17_gram114_left.bind (run row19941Orientation.signs 1 0xb652)) = box19941_17_gram115_run0 := by decide +kernel

private theorem box19941_17_gram115_run : box19941_17_gram114_left.bind (run row19941Orientation.signs 1 0xb652) = box19941_17_gram115_run0 :=
  box19941_17_gram115_run0_eq

private def box19941_17_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram115_run0 0 0 4 11 (45816331701842) false).map Grid.toRows)
private def box19941_17_gram115_left : Option (Grid 12) := box19941_17_gram115_leftRows.map Grid.ofRows
private theorem box19941_17_gram115_left_eq : splitChild? row19941Orientation.signs box19941_17_gram115_run0 0 0 4 11 (45816331701842) false = box19941_17_gram115_left := by decide +kernel

private def box19941_17_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram115_run0 0 0 4 11 (45816331701842) true).map Grid.toRows)
private def box19941_17_gram115_right : Option (Grid 12) := box19941_17_gram115_rightRows.map Grid.ofRows
private theorem box19941_17_gram115_right_eq : splitChild? row19941Orientation.signs box19941_17_gram115_run0 0 0 4 11 (45816331701842) true = box19941_17_gram115_right := by decide +kernel

private def box19941_17_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram115_left.bind (run row19941Orientation.signs 1 0xb341))).map Grid.toRows)
private def box19941_17_gram116_run0 : Option (Grid 12) := box19941_17_gram116_run0Rows.map Grid.ofRows
private theorem box19941_17_gram116_run0_eq : (box19941_17_gram115_left.bind (run row19941Orientation.signs 1 0xb341)) = box19941_17_gram116_run0 := by decide +kernel

private theorem box19941_17_gram116_run : box19941_17_gram115_left.bind (run row19941Orientation.signs 1 0xb341) = box19941_17_gram116_run0 :=
  box19941_17_gram116_run0_eq

private def box19941_17_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram116_run0 0 0 3 11 (-134170870144328) false).map Grid.toRows)
private def box19941_17_gram116_left : Option (Grid 12) := box19941_17_gram116_leftRows.map Grid.ofRows
private theorem box19941_17_gram116_left_eq : splitChild? row19941Orientation.signs box19941_17_gram116_run0 0 0 3 11 (-134170870144328) false = box19941_17_gram116_left := by decide +kernel

private def box19941_17_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram116_run0 0 0 3 11 (-134170870144328) true).map Grid.toRows)
private def box19941_17_gram116_right : Option (Grid 12) := box19941_17_gram116_rightRows.map Grid.ofRows
private theorem box19941_17_gram116_right_eq : splitChild? row19941Orientation.signs box19941_17_gram116_run0 0 0 3 11 (-134170870144328) true = box19941_17_gram116_right := by decide +kernel

private def box19941_17_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram116_left.bind (run row19941Orientation.signs 32 0x8094807390626052603287319231502184b0213032109184718390838173b073807321535362403184b02130321093b887b381b370b3b0732153704365b293b153b143b1b671b731b031))).map Grid.toRows)
private def box19941_17_gram117_run0 : Option (Grid 12) := box19941_17_gram117_run0Rows.map Grid.ofRows
private theorem box19941_17_gram117_run0_eq : (box19941_17_gram116_left.bind (run row19941Orientation.signs 32 0x8094807390626052603287319231502184b0213032109184718390838173b073807321535362403184b02130321093b887b381b370b3b0732153704365b293b153b143b1b671b731b031)) = box19941_17_gram117_run0 := by decide +kernel

private def box19941_17_gram117_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram117_run0.bind (run row19941Orientation.signs 5 0x80948073906260526032))).map Grid.toRows)
private def box19941_17_gram117_run32 : Option (Grid 12) := box19941_17_gram117_run32Rows.map Grid.ofRows
private theorem box19941_17_gram117_run32_eq : (box19941_17_gram117_run0.bind (run row19941Orientation.signs 5 0x80948073906260526032)) = box19941_17_gram117_run32 := by decide +kernel

private theorem box19941_17_gram117_run : box19941_17_gram116_left.bind (run row19941Orientation.signs 37 0x8094807390626052603287319231502184b0213032109184718390838173b073807321535362403184b02130321093b887b381b370b3b0732153704365b293b153b143b1b671b731b031) = box19941_17_gram117_run32 :=
  run_from_eq row19941Orientation.signs 32 5 0x8094807390626052603287319231502184b0213032109184718390838173b073807321535362403184b02130321093b887b381b370b3b0732153704365b293b153b143b1b671b731b031 box19941_17_gram117_run0_eq (box19941_17_gram117_run32_eq)

def box19941_17_gram117 : Tree 12 := .close 37 0x8094807390626052603287319231502184b0213032109184718390838173b073807321535362403184b02130321093b887b381b370b3b0732153704365b293b153b143b1b671b731b031
private theorem box19941_17_gram117_checked : box19941_17_gram117.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram116_left = true :=
  Tree.checkToFrom_close_eq box19941_17_gram117_run (by decide +kernel)

private def box19941_17_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram116_right.bind (run row19941Orientation.signs 3 0x708187b381b3))).map Grid.toRows)
private def box19941_17_gram118_run0 : Option (Grid 12) := box19941_17_gram118_run0Rows.map Grid.ofRows
private theorem box19941_17_gram118_run0_eq : (box19941_17_gram116_right.bind (run row19941Orientation.signs 3 0x708187b381b3)) = box19941_17_gram118_run0 := by decide +kernel

private theorem box19941_17_gram118_run : box19941_17_gram116_right.bind (run row19941Orientation.signs 3 0x708187b381b3) = box19941_17_gram118_run0 :=
  box19941_17_gram118_run0_eq

private def box19941_17_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram118_run0 0 0 1 11 (80379861973070) false).map Grid.toRows)
private def box19941_17_gram118_left : Option (Grid 12) := box19941_17_gram118_leftRows.map Grid.ofRows
private theorem box19941_17_gram118_left_eq : splitChild? row19941Orientation.signs box19941_17_gram118_run0 0 0 1 11 (80379861973070) false = box19941_17_gram118_left := by decide +kernel

private def box19941_17_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram118_run0 0 0 1 11 (80379861973070) true).map Grid.toRows)
private def box19941_17_gram118_right : Option (Grid 12) := box19941_17_gram118_rightRows.map Grid.ofRows
private theorem box19941_17_gram118_right_eq : splitChild? row19941Orientation.signs box19941_17_gram118_run0 0 0 1 11 (80379861973070) true = box19941_17_gram118_right := by decide +kernel

private def box19941_17_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram118_left.bind (run row19941Orientation.signs 22 0x605250b140b1b671b0736152653270b16320b073605270b150b14351a2b5a5b4b073b65254b1b251b051b731))).map Grid.toRows)
private def box19941_17_gram119_run0 : Option (Grid 12) := box19941_17_gram119_run0Rows.map Grid.ofRows
private theorem box19941_17_gram119_run0_eq : (box19941_17_gram118_left.bind (run row19941Orientation.signs 22 0x605250b140b1b671b0736152653270b16320b073605270b150b14351a2b5a5b4b073b65254b1b251b051b731)) = box19941_17_gram119_run0 := by decide +kernel

private theorem box19941_17_gram119_run : box19941_17_gram118_left.bind (run row19941Orientation.signs 22 0x605250b140b1b671b0736152653270b16320b073605270b150b14351a2b5a5b4b073b65254b1b251b051b731) = box19941_17_gram119_run0 :=
  box19941_17_gram119_run0_eq

private def box19941_17_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram119_run0 0 0 4 11 (34295154944766) false).map Grid.toRows)
private def box19941_17_gram119_left : Option (Grid 12) := box19941_17_gram119_leftRows.map Grid.ofRows
private theorem box19941_17_gram119_left_eq : splitChild? row19941Orientation.signs box19941_17_gram119_run0 0 0 4 11 (34295154944766) false = box19941_17_gram119_left := by decide +kernel

private def box19941_17_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram119_run0 0 0 4 11 (34295154944766) true).map Grid.toRows)
private def box19941_17_gram119_right : Option (Grid 12) := box19941_17_gram119_rightRows.map Grid.ofRows
private theorem box19941_17_gram119_right_eq : splitChild? row19941Orientation.signs box19941_17_gram119_run0 0 0 4 11 (34295154944766) true = box19941_17_gram119_right := by decide +kernel

private def box19941_17_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram119_left.bind (run row19941Orientation.signs 32 0x9062923193b091b0b980b94093b890b860b4b05480a390625062a0b140b1b051a05164b0b680b940928660b48694b05480a390625062a0b164b0b680b6a7928660b48694b654b05482a3a25350626052653250b1a671904184b064b0b680632061203210b6a760b486949184b65480a3b0732153a0436052653250b1b671a6715341403184b064b0213063206120321043bab6a760b4a8b3b7a380a3b0732153a04370b1b671a671a3415341403164b021306120321043bab6a760b4a8b3b7a32153b671a6714351a051a34153414031612043baa5b4a3b4a1b460b454b164b0))).map Grid.toRows)
private def box19941_17_gram120_run0 : Option (Grid 12) := box19941_17_gram120_run0Rows.map Grid.ofRows
private theorem box19941_17_gram120_run0_eq : (box19941_17_gram119_left.bind (run row19941Orientation.signs 32 0x9062923193b091b0b980b94093b890b860b4b05480a390625062a0b140b1b051a05164b0b680b940928660b48694b05480a390625062a0b164b0b680b6a7928660b48694b654b05482a3a25350626052653250b1a671904184b064b0b680632061203210b6a760b486949184b65480a3b0732153a0436052653250b1b671a6715341403184b064b0213063206120321043bab6a760b4a8b3b7a380a3b0732153a04370b1b671a671a3415341403164b021306120321043bab6a760b4a8b3b7a32153b671a6714351a051a34153414031612043baa5b4a3b4a1b460b454b164b0)) = box19941_17_gram120_run0 := by decide +kernel

private def box19941_17_gram120_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram120_run0.bind (run row19941Orientation.signs 32 0x9062923193b091b0b980b94093b890b860b4b05480a390625062a0b140b1b051a05164b0b680b940928660b48694b05480a390625062a0b164b0b680b6a7928660b48694b654b05482a3a25350626052653250b1a671904184b064b0b680632061203210b6a760b486949184b65480a3b0732153a0436052653250b1b671a6715341403184b064b0213063206120321043bab6a760b4a8b3b7a380a3b0732153))).map Grid.toRows)
private def box19941_17_gram120_run32 : Option (Grid 12) := box19941_17_gram120_run32Rows.map Grid.ofRows
private theorem box19941_17_gram120_run32_eq : (box19941_17_gram120_run0.bind (run row19941Orientation.signs 32 0x9062923193b091b0b980b94093b890b860b4b05480a390625062a0b140b1b051a05164b0b680b940928660b48694b05480a390625062a0b164b0b680b6a7928660b48694b654b05482a3a25350626052653250b1a671904184b064b0b680632061203210b6a760b486949184b65480a3b0732153a0436052653250b1b671a6715341403184b064b0213063206120321043bab6a760b4a8b3b7a380a3b0732153)) = box19941_17_gram120_run32 := by decide +kernel

private def box19941_17_gram120_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram120_run32.bind (run row19941Orientation.signs 32 0x9062923193b091b0b980b94093b890b860b4b05480a390625062a0b140b1b051a05164b0b680b940928660b48694b05480a390625062a0b164b0b680b6a7928660b48694b654b05482a3a25350626052653250b1a671904184b064b0b6806320))).map Grid.toRows)
private def box19941_17_gram120_run64 : Option (Grid 12) := box19941_17_gram120_run64Rows.map Grid.ofRows
private theorem box19941_17_gram120_run64_eq : (box19941_17_gram120_run32.bind (run row19941Orientation.signs 32 0x9062923193b091b0b980b94093b890b860b4b05480a390625062a0b140b1b051a05164b0b680b940928660b48694b05480a390625062a0b164b0b680b6a7928660b48694b654b05482a3a25350626052653250b1a671904184b064b0b6806320)) = box19941_17_gram120_run64 := by decide +kernel

private def box19941_17_gram120_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram120_run64.bind (run row19941Orientation.signs 16 0x9062923193b091b0b980b94093b890b860b4b05480a390625062a0b140b1b051))).map Grid.toRows)
private def box19941_17_gram120_run96 : Option (Grid 12) := box19941_17_gram120_run96Rows.map Grid.ofRows
private theorem box19941_17_gram120_run96_eq : (box19941_17_gram120_run64.bind (run row19941Orientation.signs 16 0x9062923193b091b0b980b94093b890b860b4b05480a390625062a0b140b1b051)) = box19941_17_gram120_run96 := by decide +kernel

private theorem box19941_17_gram120_run : box19941_17_gram119_left.bind (run row19941Orientation.signs 112 0x9062923193b091b0b980b94093b890b860b4b05480a390625062a0b140b1b051a05164b0b680b940928660b48694b05480a390625062a0b164b0b680b6a7928660b48694b654b05482a3a25350626052653250b1a671904184b064b0b680632061203210b6a760b486949184b65480a3b0732153a0436052653250b1b671a6715341403184b064b0213063206120321043bab6a760b4a8b3b7a380a3b0732153a04370b1b671a671a3415341403164b021306120321043bab6a760b4a8b3b7a32153b671a6714351a051a34153414031612043baa5b4a3b4a1b460b454b164b0) = box19941_17_gram120_run96 :=
  run_from_eq row19941Orientation.signs 32 80 0x9062923193b091b0b980b94093b890b860b4b05480a390625062a0b140b1b051a05164b0b680b940928660b48694b05480a390625062a0b164b0b680b6a7928660b48694b654b05482a3a25350626052653250b1a671904184b064b0b680632061203210b6a760b486949184b65480a3b0732153a0436052653250b1b671a6715341403184b064b0213063206120321043bab6a760b4a8b3b7a380a3b0732153a04370b1b671a671a3415341403164b021306120321043bab6a760b4a8b3b7a32153b671a6714351a051a34153414031612043baa5b4a3b4a1b460b454b164b0 box19941_17_gram120_run0_eq (run_from_eq row19941Orientation.signs 32 48 0x9062923193b091b0b980b94093b890b860b4b05480a390625062a0b140b1b051a05164b0b680b940928660b48694b05480a390625062a0b164b0b680b6a7928660b48694b654b05482a3a25350626052653250b1a671904184b064b0b680632061203210b6a760b486949184b65480a3b0732153a0436052653250b1b671a6715341403184b064b0213063206120321043bab6a760b4a8b3b7a380a3b0732153 box19941_17_gram120_run32_eq (run_from_eq row19941Orientation.signs 32 16 0x9062923193b091b0b980b94093b890b860b4b05480a390625062a0b140b1b051a05164b0b680b940928660b48694b05480a390625062a0b164b0b680b6a7928660b48694b654b05482a3a25350626052653250b1a671904184b064b0b6806320 box19941_17_gram120_run64_eq (box19941_17_gram120_run96_eq)))

def box19941_17_gram120 : Tree 12 := .close 112 0x9062923193b091b0b980b94093b890b860b4b05480a390625062a0b140b1b051a05164b0b680b940928660b48694b05480a390625062a0b164b0b680b6a7928660b48694b654b05482a3a25350626052653250b1a671904184b064b0b680632061203210b6a760b486949184b65480a3b0732153a0436052653250b1b671a6715341403184b064b0213063206120321043bab6a760b4a8b3b7a380a3b0732153a04370b1b671a671a3415341403164b021306120321043bab6a760b4a8b3b7a32153b671a6714351a051a34153414031612043baa5b4a3b4a1b460b454b164b0
private theorem box19941_17_gram120_checked : box19941_17_gram120.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram119_left = true :=
  Tree.checkToFrom_close_eq box19941_17_gram120_run (by decide +kernel)

private def box19941_17_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram119_right.bind (run row19941Orientation.signs 16 0xb6a7a6326532b67163206120a653a253a0517051a34175baa5b4a1b454b140b1))).map Grid.toRows)
private def box19941_17_gram121_run0 : Option (Grid 12) := box19941_17_gram121_run0Rows.map Grid.ofRows
private theorem box19941_17_gram121_run0_eq : (box19941_17_gram119_right.bind (run row19941Orientation.signs 16 0xb6a7a6326532b67163206120a653a253a0517051a34175baa5b4a1b454b140b1)) = box19941_17_gram121_run0 := by decide +kernel

private theorem box19941_17_gram121_run : box19941_17_gram119_right.bind (run row19941Orientation.signs 16 0xb6a7a6326532b67163206120a653a253a0517051a34175baa5b4a1b454b140b1) = box19941_17_gram121_run0 :=
  box19941_17_gram121_run0_eq

private def box19941_17_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram121_run0 0 0 3 11 (-124557131194314) false).map Grid.toRows)
private def box19941_17_gram121_left : Option (Grid 12) := box19941_17_gram121_leftRows.map Grid.ofRows
private theorem box19941_17_gram121_left_eq : splitChild? row19941Orientation.signs box19941_17_gram121_run0 0 0 3 11 (-124557131194314) false = box19941_17_gram121_left := by decide +kernel

private def box19941_17_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram121_run0 0 0 3 11 (-124557131194314) true).map Grid.toRows)
private def box19941_17_gram121_right : Option (Grid 12) := box19941_17_gram121_rightRows.map Grid.ofRows
private theorem box19941_17_gram121_right_eq : splitChild? row19941Orientation.signs box19941_17_gram121_run0 0 0 3 11 (-124557131194314) true = box19941_17_gram121_right := by decide +kernel

private def box19941_17_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram121_left.bind (run row19941Orientation.signs 32 0x90849062927197618490918480a390629271726184b061b0b680928661b4a0b460b486949184b654b05482a380a350629781a051903184b064b0b6806520b6a760b486949184a8b380a371838173605250b140b1b671a051a34184b064b0a630612093b8b6a7a0b460b450b4a8b387b381b3b07343b1b671b731))).map Grid.toRows)
private def box19941_17_gram122_run0 : Option (Grid 12) := box19941_17_gram122_run0Rows.map Grid.ofRows
private theorem box19941_17_gram122_run0_eq : (box19941_17_gram121_left.bind (run row19941Orientation.signs 32 0x90849062927197618490918480a390629271726184b061b0b680928661b4a0b460b486949184b654b05482a380a350629781a051903184b064b0b6806520b6a760b486949184a8b380a371838173605250b140b1b671a051a34184b064b0a630612093b8b6a7a0b460b450b4a8b387b381b3b07343b1b671b731)) = box19941_17_gram122_run0 := by decide +kernel

private def box19941_17_gram122_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram122_run0.bind (run row19941Orientation.signs 29 0x90849062927197618490918480a390629271726184b061b0b680928661b4a0b460b486949184b654b05482a380a350629781a051903184b064b0))).map Grid.toRows)
private def box19941_17_gram122_run32 : Option (Grid 12) := box19941_17_gram122_run32Rows.map Grid.ofRows
private theorem box19941_17_gram122_run32_eq : (box19941_17_gram122_run0.bind (run row19941Orientation.signs 29 0x90849062927197618490918480a390629271726184b061b0b680928661b4a0b460b486949184b654b05482a380a350629781a051903184b064b0)) = box19941_17_gram122_run32 := by decide +kernel

private theorem box19941_17_gram122_run : box19941_17_gram121_left.bind (run row19941Orientation.signs 61 0x90849062927197618490918480a390629271726184b061b0b680928661b4a0b460b486949184b654b05482a380a350629781a051903184b064b0b6806520b6a760b486949184a8b380a371838173605250b140b1b671a051a34184b064b0a630612093b8b6a7a0b460b450b4a8b387b381b3b07343b1b671b731) = box19941_17_gram122_run32 :=
  run_from_eq row19941Orientation.signs 32 29 0x90849062927197618490918480a390629271726184b061b0b680928661b4a0b460b486949184b654b05482a380a350629781a051903184b064b0b6806520b6a760b486949184a8b380a371838173605250b140b1b671a051a34184b064b0a630612093b8b6a7a0b460b450b4a8b387b381b3b07343b1b671b731 box19941_17_gram122_run0_eq (box19941_17_gram122_run32_eq)

def box19941_17_gram122 : Tree 12 := .close 61 0x90849062927197618490918480a390629271726184b061b0b680928661b4a0b460b486949184b654b05482a380a350629781a051903184b064b0b6806520b6a760b486949184a8b380a371838173605250b140b1b671a051a34184b064b0a630612093b8b6a7a0b460b450b4a8b387b381b3b07343b1b671b731
private theorem box19941_17_gram122_checked : box19941_17_gram122.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram121_left = true :=
  Tree.checkToFrom_close_eq box19941_17_gram122_run (by decide +kernel)

private def box19941_17_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram121_right.bind (run row19941Orientation.signs 32 0x64988496869486b3b6a3a6b1a34184b064b063b043b061b0b63061b4b05450626052652060b464b0b680b6a7869480a3a05184b064b0a6306320a0b460b480a3605250b140b1b671a051612060b450b4a8b3a0b3b073))).map Grid.toRows)
private def box19941_17_gram123_run0 : Option (Grid 12) := box19941_17_gram123_run0Rows.map Grid.ofRows
private theorem box19941_17_gram123_run0_eq : (box19941_17_gram121_right.bind (run row19941Orientation.signs 32 0x64988496869486b3b6a3a6b1a34184b064b063b043b061b0b63061b4b05450626052652060b464b0b680b6a7869480a3a05184b064b0a6306320a0b460b480a3605250b140b1b671a051612060b450b4a8b3a0b3b073)) = box19941_17_gram123_run0 := by decide +kernel

private def box19941_17_gram123_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram123_run0.bind (run row19941Orientation.signs 11 0x64988496869486b3b6a3a6b1a34184b064b063b043b0))).map Grid.toRows)
private def box19941_17_gram123_run32 : Option (Grid 12) := box19941_17_gram123_run32Rows.map Grid.ofRows
private theorem box19941_17_gram123_run32_eq : (box19941_17_gram123_run0.bind (run row19941Orientation.signs 11 0x64988496869486b3b6a3a6b1a34184b064b063b043b0)) = box19941_17_gram123_run32 := by decide +kernel

private theorem box19941_17_gram123_run : box19941_17_gram121_right.bind (run row19941Orientation.signs 43 0x64988496869486b3b6a3a6b1a34184b064b063b043b061b0b63061b4b05450626052652060b464b0b680b6a7869480a3a05184b064b0a6306320a0b460b480a3605250b140b1b671a051612060b450b4a8b3a0b3b073) = box19941_17_gram123_run32 :=
  run_from_eq row19941Orientation.signs 32 11 0x64988496869486b3b6a3a6b1a34184b064b063b043b061b0b63061b4b05450626052652060b464b0b680b6a7869480a3a05184b064b0a6306320a0b460b480a3605250b140b1b671a051612060b450b4a8b3a0b3b073 box19941_17_gram123_run0_eq (box19941_17_gram123_run32_eq)

def box19941_17_gram123 : Tree 12 := .close 43 0x64988496869486b3b6a3a6b1a34184b064b063b043b061b0b63061b4b05450626052652060b464b0b680b6a7869480a3a05184b064b0a6306320a0b460b480a3605250b140b1b671a051612060b450b4a8b3a0b3b073
private theorem box19941_17_gram123_checked : box19941_17_gram123.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram121_right = true :=
  Tree.checkToFrom_close_eq box19941_17_gram123_run (by decide +kernel)

def box19941_17_gram121 : Tree 12 := .split 16 0xb6a7a6326532b67163206120a653a253a0517051a34175baa5b4a1b454b140b1 3 11 (-124557131194314) box19941_17_gram122 box19941_17_gram123
private theorem box19941_17_gram121_checked : box19941_17_gram121.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram119_right = true :=
  Tree.checkToFrom_split_eq box19941_17_gram121_run box19941_17_gram121_left_eq box19941_17_gram121_right_eq box19941_17_gram122_checked box19941_17_gram123_checked

def box19941_17_gram119 : Tree 12 := .split 22 0x605250b140b1b671b0736152653270b16320b073605270b150b14351a2b5a5b4b073b65254b1b251b051b731 4 11 (34295154944766) box19941_17_gram120 box19941_17_gram121
private theorem box19941_17_gram119_checked : box19941_17_gram119.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram118_left = true :=
  Tree.checkToFrom_split_eq box19941_17_gram119_run box19941_17_gram119_left_eq box19941_17_gram119_right_eq box19941_17_gram120_checked box19941_17_gram121_checked

private def box19941_17_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram118_right.bind (run row19941Orientation.signs 32 0xb671612060b464b0b6a7a6326532b671a671632061206052653250b14031632043baa8b3a1b3b073a253605250b17081a341a2b5a5b4a1b481b3b07354b143b1b251b051b731))).map Grid.toRows)
private def box19941_17_gram124_run0 : Option (Grid 12) := box19941_17_gram124_run0Rows.map Grid.ofRows
private theorem box19941_17_gram124_run0_eq : (box19941_17_gram118_right.bind (run row19941Orientation.signs 32 0xb671612060b464b0b6a7a6326532b671a671632061206052653250b14031632043baa8b3a1b3b073a253605250b17081a341a2b5a5b4a1b481b3b07354b143b1b251b051b731)) = box19941_17_gram124_run0 := by decide +kernel

private def box19941_17_gram124_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram124_run0.bind (run row19941Orientation.signs 3 0xb671612060b4))).map Grid.toRows)
private def box19941_17_gram124_run32 : Option (Grid 12) := box19941_17_gram124_run32Rows.map Grid.ofRows
private theorem box19941_17_gram124_run32_eq : (box19941_17_gram124_run0.bind (run row19941Orientation.signs 3 0xb671612060b4)) = box19941_17_gram124_run32 := by decide +kernel

private theorem box19941_17_gram124_run : box19941_17_gram118_right.bind (run row19941Orientation.signs 35 0xb671612060b464b0b6a7a6326532b671a671632061206052653250b14031632043baa8b3a1b3b073a253605250b17081a341a2b5a5b4a1b481b3b07354b143b1b251b051b731) = box19941_17_gram124_run32 :=
  run_from_eq row19941Orientation.signs 32 3 0xb671612060b464b0b6a7a6326532b671a671632061206052653250b14031632043baa8b3a1b3b073a253605250b17081a341a2b5a5b4a1b481b3b07354b143b1b251b051b731 box19941_17_gram124_run0_eq (box19941_17_gram124_run32_eq)

private def box19941_17_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram124_run32 0 0 4 11 (34295154944766) false).map Grid.toRows)
private def box19941_17_gram124_left : Option (Grid 12) := box19941_17_gram124_leftRows.map Grid.ofRows
private theorem box19941_17_gram124_left_eq : splitChild? row19941Orientation.signs box19941_17_gram124_run32 0 0 4 11 (34295154944766) false = box19941_17_gram124_left := by decide +kernel

private def box19941_17_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram124_run32 0 0 4 11 (34295154944766) true).map Grid.toRows)
private def box19941_17_gram124_right : Option (Grid 12) := box19941_17_gram124_rightRows.map Grid.ofRows
private theorem box19941_17_gram124_right_eq : splitChild? row19941Orientation.signs box19941_17_gram124_run32 0 0 4 11 (34295154944766) true = box19941_17_gram124_right := by decide +kernel

private def box19941_17_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram124_left.bind (run row19941Orientation.signs 32 0x6094908490626052653263b192b15041403184b0b98061306320321043bab6a763a7907660b491a4b974a974a674a1b3b7a397a374a3b2a380a3a2532153a0436052b341a3415341b04190415041a531a031403164b074ba43bab6a7b265a9b4a3b4a1b49184b65454b143b1a67184b0))).map Grid.toRows)
private def box19941_17_gram125_run0 : Option (Grid 12) := box19941_17_gram125_run0Rows.map Grid.ofRows
private theorem box19941_17_gram125_run0_eq : (box19941_17_gram124_left.bind (run row19941Orientation.signs 32 0x6094908490626052653263b192b15041403184b0b98061306320321043bab6a763a7907660b491a4b974a974a674a1b3b7a397a374a3b2a380a3a2532153a0436052b341a3415341b04190415041a531a031403164b074ba43bab6a7b265a9b4a3b4a1b49184b65454b143b1a67184b0)) = box19941_17_gram125_run0 := by decide +kernel

private def box19941_17_gram125_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram125_run0.bind (run row19941Orientation.signs 24 0x6094908490626052653263b192b15041403184b0b98061306320321043bab6a763a7907660b491a4b974a974a674a1b3))).map Grid.toRows)
private def box19941_17_gram125_run32 : Option (Grid 12) := box19941_17_gram125_run32Rows.map Grid.ofRows
private theorem box19941_17_gram125_run32_eq : (box19941_17_gram125_run0.bind (run row19941Orientation.signs 24 0x6094908490626052653263b192b15041403184b0b98061306320321043bab6a763a7907660b491a4b974a974a674a1b3)) = box19941_17_gram125_run32 := by decide +kernel

private theorem box19941_17_gram125_run : box19941_17_gram124_left.bind (run row19941Orientation.signs 56 0x6094908490626052653263b192b15041403184b0b98061306320321043bab6a763a7907660b491a4b974a974a674a1b3b7a397a374a3b2a380a3a2532153a0436052b341a3415341b04190415041a531a031403164b074ba43bab6a7b265a9b4a3b4a1b49184b65454b143b1a67184b0) = box19941_17_gram125_run32 :=
  run_from_eq row19941Orientation.signs 32 24 0x6094908490626052653263b192b15041403184b0b98061306320321043bab6a763a7907660b491a4b974a974a674a1b3b7a397a374a3b2a380a3a2532153a0436052b341a3415341b04190415041a531a031403164b074ba43bab6a7b265a9b4a3b4a1b49184b65454b143b1a67184b0 box19941_17_gram125_run0_eq (box19941_17_gram125_run32_eq)

def box19941_17_gram125 : Tree 12 := .close 56 0x6094908490626052653263b192b15041403184b0b98061306320321043bab6a763a7907660b491a4b974a974a674a1b3b7a397a374a3b2a380a3a2532153a0436052b341a3415341b04190415041a531a031403164b074ba43bab6a7b265a9b4a3b4a1b49184b65454b143b1a67184b0
private theorem box19941_17_gram125_checked : box19941_17_gram125.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram124_left = true :=
  Tree.checkToFrom_close_eq box19941_17_gram125_run (by decide +kernel)

private def box19941_17_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram124_right.bind (run row19941Orientation.signs 32 0x8094906292b1b980b9409184908480a39062904184b09286b26560b486949184b654a8b381b382a380a38173b073a253605250b1b341a341403184b064b043bab6a7a8b387b380a3b073a6534351a051b341a341403143baa5b4a1b4b65454b1))).map Grid.toRows)
private def box19941_17_gram126_run0 : Option (Grid 12) := box19941_17_gram126_run0Rows.map Grid.ofRows
private theorem box19941_17_gram126_run0_eq : (box19941_17_gram124_right.bind (run row19941Orientation.signs 32 0x8094906292b1b980b9409184908480a39062904184b09286b26560b486949184b654a8b381b382a380a38173b073a253605250b1b341a341403184b064b043bab6a7a8b387b380a3b073a6534351a051b341a341403143baa5b4a1b4b65454b1)) = box19941_17_gram126_run0 := by decide +kernel

private def box19941_17_gram126_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram126_run0.bind (run row19941Orientation.signs 16 0x8094906292b1b980b9409184908480a39062904184b09286b26560b486949184))).map Grid.toRows)
private def box19941_17_gram126_run32 : Option (Grid 12) := box19941_17_gram126_run32Rows.map Grid.ofRows
private theorem box19941_17_gram126_run32_eq : (box19941_17_gram126_run0.bind (run row19941Orientation.signs 16 0x8094906292b1b980b9409184908480a39062904184b09286b26560b486949184)) = box19941_17_gram126_run32 := by decide +kernel

private theorem box19941_17_gram126_run : box19941_17_gram124_right.bind (run row19941Orientation.signs 48 0x8094906292b1b980b9409184908480a39062904184b09286b26560b486949184b654a8b381b382a380a38173b073a253605250b1b341a341403184b064b043bab6a7a8b387b380a3b073a6534351a051b341a341403143baa5b4a1b4b65454b1) = box19941_17_gram126_run32 :=
  run_from_eq row19941Orientation.signs 32 16 0x8094906292b1b980b9409184908480a39062904184b09286b26560b486949184b654a8b381b382a380a38173b073a253605250b1b341a341403184b064b043bab6a7a8b387b380a3b073a6534351a051b341a341403143baa5b4a1b4b65454b1 box19941_17_gram126_run0_eq (box19941_17_gram126_run32_eq)

def box19941_17_gram126 : Tree 12 := .close 48 0x8094906292b1b980b9409184908480a39062904184b09286b26560b486949184b654a8b381b382a380a38173b073a253605250b1b341a341403184b064b043bab6a7a8b387b380a3b073a6534351a051b341a341403143baa5b4a1b4b65454b1
private theorem box19941_17_gram126_checked : box19941_17_gram126.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram124_right = true :=
  Tree.checkToFrom_close_eq box19941_17_gram126_run (by decide +kernel)

def box19941_17_gram124 : Tree 12 := .split 35 0xb671612060b464b0b6a7a6326532b671a671632061206052653250b14031632043baa8b3a1b3b073a253605250b17081a341a2b5a5b4a1b481b3b07354b143b1b251b051b731 4 11 (34295154944766) box19941_17_gram125 box19941_17_gram126
private theorem box19941_17_gram124_checked : box19941_17_gram124.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram118_right = true :=
  Tree.checkToFrom_split_eq box19941_17_gram124_run box19941_17_gram124_left_eq box19941_17_gram124_right_eq box19941_17_gram125_checked box19941_17_gram126_checked

def box19941_17_gram118 : Tree 12 := .split 3 0x708187b381b3 1 11 (80379861973070) box19941_17_gram119 box19941_17_gram124
private theorem box19941_17_gram118_checked : box19941_17_gram118.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram116_right = true :=
  Tree.checkToFrom_split_eq box19941_17_gram118_run box19941_17_gram118_left_eq box19941_17_gram118_right_eq box19941_17_gram119_checked box19941_17_gram124_checked

def box19941_17_gram116 : Tree 12 := .split 1 0xb341 3 11 (-134170870144328) box19941_17_gram117 box19941_17_gram118
private theorem box19941_17_gram116_checked : box19941_17_gram116.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram115_left = true :=
  Tree.checkToFrom_split_eq box19941_17_gram116_run box19941_17_gram116_left_eq box19941_17_gram116_right_eq box19941_17_gram117_checked box19941_17_gram118_checked

private def box19941_17_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram115_right.bind (run row19941Orientation.signs 1 0x74ba))).map Grid.toRows)
private def box19941_17_gram127_run0 : Option (Grid 12) := box19941_17_gram127_run0Rows.map Grid.ofRows
private theorem box19941_17_gram127_run0_eq : (box19941_17_gram115_right.bind (run row19941Orientation.signs 1 0x74ba)) = box19941_17_gram127_run0 := by decide +kernel

private theorem box19941_17_gram127_run : box19941_17_gram115_right.bind (run row19941Orientation.signs 1 0x74ba) = box19941_17_gram127_run0 :=
  box19941_17_gram127_run0_eq

private def box19941_17_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram127_run0 0 0 3 11 (-129419768667171) false).map Grid.toRows)
private def box19941_17_gram127_left : Option (Grid 12) := box19941_17_gram127_leftRows.map Grid.ofRows
private theorem box19941_17_gram127_left_eq : splitChild? row19941Orientation.signs box19941_17_gram127_run0 0 0 3 11 (-129419768667171) false = box19941_17_gram127_left := by decide +kernel

private def box19941_17_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram127_run0 0 0 3 11 (-129419768667171) true).map Grid.toRows)
private def box19941_17_gram127_right : Option (Grid 12) := box19941_17_gram127_rightRows.map Grid.ofRows
private theorem box19941_17_gram127_right_eq : splitChild? row19941Orientation.signs box19941_17_gram127_run0 0 0 3 11 (-129419768667171) true = box19941_17_gram127_right := by decide +kernel

private def box19941_17_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram127_left.bind (run row19941Orientation.signs 32 0x61b460b491847183817384b064b087b381b3b07380736052b3417031403143b087b37183b073b671b341403143b06120403143b060b487b381b3b07343b150b1b341403143b0b6a7a674b073b341403164b043b0b6a7a674b073b341403164b043b0b6a7a674b073605243b150b1b671b341703140317183b07387b381b343b1b34174ba70b464b143b1b671b731b031))).map Grid.toRows)
private def box19941_17_gram128_run0 : Option (Grid 12) := box19941_17_gram128_run0Rows.map Grid.ofRows
private theorem box19941_17_gram128_run0_eq : (box19941_17_gram127_left.bind (run row19941Orientation.signs 32 0x61b460b491847183817384b064b087b381b3b07380736052b3417031403143b087b37183b073b671b341403143b06120403143b060b487b381b3b07343b150b1b341403143b0b6a7a674b073b341403164b043b0b6a7a674b073b341403164b043b0b6a7a674b073605243b150b1b671b341703140317183b07387b381b343b1b34174ba70b464b143b1b671b731b031)) = box19941_17_gram128_run0 := by decide +kernel

private def box19941_17_gram128_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram128_run0.bind (run row19941Orientation.signs 32 0x61b460b491847183817384b064b087b381b3b07380736052b3417031403143b087b37183b073b671b341403143b06120403143b060b487b381b3b07343b150b1b341403143b0b6a7a674b073b3414031))).map Grid.toRows)
private def box19941_17_gram128_run32 : Option (Grid 12) := box19941_17_gram128_run32Rows.map Grid.ofRows
private theorem box19941_17_gram128_run32_eq : (box19941_17_gram128_run0.bind (run row19941Orientation.signs 32 0x61b460b491847183817384b064b087b381b3b07380736052b3417031403143b087b37183b073b671b341403143b06120403143b060b487b381b3b07343b150b1b341403143b0b6a7a674b073b3414031)) = box19941_17_gram128_run32 := by decide +kernel

private def box19941_17_gram128_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram128_run32.bind (run row19941Orientation.signs 8 0x61b460b491847183817384b064b087b3))).map Grid.toRows)
private def box19941_17_gram128_run64 : Option (Grid 12) := box19941_17_gram128_run64Rows.map Grid.ofRows
private theorem box19941_17_gram128_run64_eq : (box19941_17_gram128_run32.bind (run row19941Orientation.signs 8 0x61b460b491847183817384b064b087b3)) = box19941_17_gram128_run64 := by decide +kernel

private theorem box19941_17_gram128_run : box19941_17_gram127_left.bind (run row19941Orientation.signs 72 0x61b460b491847183817384b064b087b381b3b07380736052b3417031403143b087b37183b073b671b341403143b06120403143b060b487b381b3b07343b150b1b341403143b0b6a7a674b073b341403164b043b0b6a7a674b073b341403164b043b0b6a7a674b073605243b150b1b671b341703140317183b07387b381b343b1b34174ba70b464b143b1b671b731b031) = box19941_17_gram128_run64 :=
  run_from_eq row19941Orientation.signs 32 40 0x61b460b491847183817384b064b087b381b3b07380736052b3417031403143b087b37183b073b671b341403143b06120403143b060b487b381b3b07343b150b1b341403143b0b6a7a674b073b341403164b043b0b6a7a674b073b341403164b043b0b6a7a674b073605243b150b1b671b341703140317183b07387b381b343b1b34174ba70b464b143b1b671b731b031 box19941_17_gram128_run0_eq (run_from_eq row19941Orientation.signs 32 8 0x61b460b491847183817384b064b087b381b3b07380736052b3417031403143b087b37183b073b671b341403143b06120403143b060b487b381b3b07343b150b1b341403143b0b6a7a674b073b3414031 box19941_17_gram128_run32_eq (box19941_17_gram128_run64_eq))

private def box19941_17_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram128_run64 0 0 1 11 (80379861973070) false).map Grid.toRows)
private def box19941_17_gram128_left : Option (Grid 12) := box19941_17_gram128_leftRows.map Grid.ofRows
private theorem box19941_17_gram128_left_eq : splitChild? row19941Orientation.signs box19941_17_gram128_run64 0 0 1 11 (80379861973070) false = box19941_17_gram128_left := by decide +kernel

private def box19941_17_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram128_run64 0 0 1 11 (80379861973070) true).map Grid.toRows)
private def box19941_17_gram128_right : Option (Grid 12) := box19941_17_gram128_rightRows.map Grid.ofRows
private theorem box19941_17_gram128_right_eq : splitChild? row19941Orientation.signs box19941_17_gram128_run64 0 0 1 11 (80379861973070) true = box19941_17_gram128_right := by decide +kernel

private def box19941_17_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram128_left.bind (run row19941Orientation.signs 27 0x8094906292719761726161b0b6a761b460b4a6749174b07372536052653274b164b163b150b140b19781b671b341b731b03190316120))).map Grid.toRows)
private def box19941_17_gram129_run0 : Option (Grid 12) := box19941_17_gram129_run0Rows.map Grid.ofRows
private theorem box19941_17_gram129_run0_eq : (box19941_17_gram128_left.bind (run row19941Orientation.signs 27 0x8094906292719761726161b0b6a761b460b4a6749174b07372536052653274b164b163b150b140b19781b671b341b731b03190316120)) = box19941_17_gram129_run0 := by decide +kernel

private theorem box19941_17_gram129_run : box19941_17_gram128_left.bind (run row19941Orientation.signs 27 0x8094906292719761726161b0b6a761b460b4a6749174b07372536052653274b164b163b150b140b19781b671b341b731b03190316120) = box19941_17_gram129_run0 :=
  box19941_17_gram129_run0_eq

def box19941_17_gram129 : Tree 12 := .close 27 0x8094906292719761726161b0b6a761b460b4a6749174b07372536052653274b164b163b150b140b19781b671b341b731b03190316120
private theorem box19941_17_gram129_checked : box19941_17_gram129.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram128_left = true :=
  Tree.checkToFrom_close_eq box19941_17_gram129_run (by decide +kernel)

private def box19941_17_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram128_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_17_gram130_run0 : Option (Grid 12) := box19941_17_gram130_run0Rows.map Grid.ofRows
private theorem box19941_17_gram130_run0_eq : (box19941_17_gram128_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_17_gram130_run0 := by decide +kernel

private theorem box19941_17_gram130_run : box19941_17_gram128_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_17_gram130_run0 :=
  box19941_17_gram130_run0_eq

def box19941_17_gram130 : Tree 12 := .close 1 0xb031
private theorem box19941_17_gram130_checked : box19941_17_gram130.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram128_right = true :=
  Tree.checkToFrom_close_eq box19941_17_gram130_run (by decide +kernel)

def box19941_17_gram128 : Tree 12 := .split 72 0x61b460b491847183817384b064b087b381b3b07380736052b3417031403143b087b37183b073b671b341403143b06120403143b060b487b381b3b07343b150b1b341403143b0b6a7a674b073b341403164b043b0b6a7a674b073b341403164b043b0b6a7a674b073605243b150b1b671b341703140317183b07387b381b343b1b34174ba70b464b143b1b671b731b031 1 11 (80379861973070) box19941_17_gram129 box19941_17_gram130
private theorem box19941_17_gram128_checked : box19941_17_gram128.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram127_left = true :=
  Tree.checkToFrom_split_eq box19941_17_gram128_run box19941_17_gram128_left_eq box19941_17_gram128_right_eq box19941_17_gram129_checked box19941_17_gram130_checked

private def box19941_17_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram127_right.bind (run row19941Orientation.signs 6 0x70818173b073708187b381b3))).map Grid.toRows)
private def box19941_17_gram131_run0 : Option (Grid 12) := box19941_17_gram131_run0Rows.map Grid.ofRows
private theorem box19941_17_gram131_run0_eq : (box19941_17_gram127_right.bind (run row19941Orientation.signs 6 0x70818173b073708187b381b3)) = box19941_17_gram131_run0 := by decide +kernel

private theorem box19941_17_gram131_run : box19941_17_gram127_right.bind (run row19941Orientation.signs 6 0x70818173b073708187b381b3) = box19941_17_gram131_run0 :=
  box19941_17_gram131_run0_eq

private def box19941_17_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram131_run0 0 0 1 11 (80379861973070) false).map Grid.toRows)
private def box19941_17_gram131_left : Option (Grid 12) := box19941_17_gram131_leftRows.map Grid.ofRows
private theorem box19941_17_gram131_left_eq : splitChild? row19941Orientation.signs box19941_17_gram131_run0 0 0 1 11 (80379861973070) false = box19941_17_gram131_left := by decide +kernel

private def box19941_17_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram131_run0 0 0 1 11 (80379861973070) true).map Grid.toRows)
private def box19941_17_gram131_right : Option (Grid 12) := box19941_17_gram131_rightRows.map Grid.ofRows
private theorem box19941_17_gram131_right_eq : splitChild? row19941Orientation.signs box19941_17_gram131_run0 0 0 1 11 (80379861973070) true = box19941_17_gram131_right := by decide +kernel

private def box19941_17_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram131_left.bind (run row19941Orientation.signs 18 0x6052653250b16320b0736052653250b1632070b3b073b652605270b150b1b251b051b731))).map Grid.toRows)
private def box19941_17_gram132_run0 : Option (Grid 12) := box19941_17_gram132_run0Rows.map Grid.ofRows
private theorem box19941_17_gram132_run0_eq : (box19941_17_gram131_left.bind (run row19941Orientation.signs 18 0x6052653250b16320b0736052653250b1632070b3b073b652605270b150b1b251b051b731)) = box19941_17_gram132_run0 := by decide +kernel

private theorem box19941_17_gram132_run : box19941_17_gram131_left.bind (run row19941Orientation.signs 18 0x6052653250b16320b0736052653250b1632070b3b073b652605270b150b1b251b051b731) = box19941_17_gram132_run0 :=
  box19941_17_gram132_run0_eq

private def box19941_17_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram132_run0 0 0 4 11 (57337508458918) false).map Grid.toRows)
private def box19941_17_gram132_left : Option (Grid 12) := box19941_17_gram132_leftRows.map Grid.ofRows
private theorem box19941_17_gram132_left_eq : splitChild? row19941Orientation.signs box19941_17_gram132_run0 0 0 4 11 (57337508458918) false = box19941_17_gram132_left := by decide +kernel

private def box19941_17_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram132_run0 0 0 4 11 (57337508458918) true).map Grid.toRows)
private def box19941_17_gram132_right : Option (Grid 12) := box19941_17_gram132_rightRows.map Grid.ofRows
private theorem box19941_17_gram132_right_eq : splitChild? row19941Orientation.signs box19941_17_gram132_run0 0 0 4 11 (57337508458918) true = box19941_17_gram132_right := by decide +kernel

private def box19941_17_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram132_left.bind (run row19941Orientation.signs 32 0x8094906292719761726197a661b49184a96461526532a6b1b6a184b064b063b061b0b630b054506261b460b4b654653264b1b6806120b6a7637561b460b48694653264b0b680a630b6a763758694653264b0a630b6a7637560b4a6536532b671a3416120637560b4817364b1b6714351a05184b0612075ba71baa5b4a1b454b140b1))).map Grid.toRows)
private def box19941_17_gram133_run0 : Option (Grid 12) := box19941_17_gram133_run0Rows.map Grid.ofRows
private theorem box19941_17_gram133_run0_eq : (box19941_17_gram132_left.bind (run row19941Orientation.signs 32 0x8094906292719761726197a661b49184a96461526532a6b1b6a184b064b063b061b0b630b054506261b460b4b654653264b1b6806120b6a7637561b460b48694653264b0b680a630b6a763758694653264b0a630b6a7637560b4a6536532b671a3416120637560b4817364b1b6714351a05184b0612075ba71baa5b4a1b454b140b1)) = box19941_17_gram133_run0 := by decide +kernel

private def box19941_17_gram133_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram133_run0.bind (run row19941Orientation.signs 32 0x8094906292719761726197a661b49184a96461526532a6b1b6a184b064b063b061b0b630b054506261b460b4b654653264b1b6806120b6a7637561b460b486946532))).map Grid.toRows)
private def box19941_17_gram133_run32 : Option (Grid 12) := box19941_17_gram133_run32Rows.map Grid.ofRows
private theorem box19941_17_gram133_run32_eq : (box19941_17_gram133_run0.bind (run row19941Orientation.signs 32 0x8094906292719761726197a661b49184a96461526532a6b1b6a184b064b063b061b0b630b054506261b460b4b654653264b1b6806120b6a7637561b460b486946532)) = box19941_17_gram133_run32 := by decide +kernel

private def box19941_17_gram133_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram133_run32.bind (run row19941Orientation.signs 1 0x8094))).map Grid.toRows)
private def box19941_17_gram133_run64 : Option (Grid 12) := box19941_17_gram133_run64Rows.map Grid.ofRows
private theorem box19941_17_gram133_run64_eq : (box19941_17_gram133_run32.bind (run row19941Orientation.signs 1 0x8094)) = box19941_17_gram133_run64 := by decide +kernel

private theorem box19941_17_gram133_run : box19941_17_gram132_left.bind (run row19941Orientation.signs 65 0x8094906292719761726197a661b49184a96461526532a6b1b6a184b064b063b061b0b630b054506261b460b4b654653264b1b6806120b6a7637561b460b48694653264b0b680a630b6a763758694653264b0a630b6a7637560b4a6536532b671a3416120637560b4817364b1b6714351a05184b0612075ba71baa5b4a1b454b140b1) = box19941_17_gram133_run64 :=
  run_from_eq row19941Orientation.signs 32 33 0x8094906292719761726197a661b49184a96461526532a6b1b6a184b064b063b061b0b630b054506261b460b4b654653264b1b6806120b6a7637561b460b48694653264b0b680a630b6a763758694653264b0a630b6a7637560b4a6536532b671a3416120637560b4817364b1b6714351a05184b0612075ba71baa5b4a1b454b140b1 box19941_17_gram133_run0_eq (run_from_eq row19941Orientation.signs 32 1 0x8094906292719761726197a661b49184a96461526532a6b1b6a184b064b063b061b0b630b054506261b460b4b654653264b1b6806120b6a7637561b460b486946532 box19941_17_gram133_run32_eq (box19941_17_gram133_run64_eq))

def box19941_17_gram133 : Tree 12 := .close 65 0x8094906292719761726197a661b49184a96461526532a6b1b6a184b064b063b061b0b630b054506261b460b4b654653264b1b6806120b6a7637561b460b48694653264b0b680a630b6a763758694653264b0a630b6a7637560b4a6536532b671a3416120637560b4817364b1b6714351a05184b0612075ba71baa5b4a1b454b140b1
private theorem box19941_17_gram133_checked : box19941_17_gram133.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram132_left = true :=
  Tree.checkToFrom_close_eq box19941_17_gram133_run (by decide +kernel)

private def box19941_17_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram132_right.bind (run row19941Orientation.signs 6 0xba71b7a1b74174ba71baa1b4))).map Grid.toRows)
private def box19941_17_gram134_run0 : Option (Grid 12) := box19941_17_gram134_run0Rows.map Grid.ofRows
private theorem box19941_17_gram134_run0_eq : (box19941_17_gram132_right.bind (run row19941Orientation.signs 6 0xba71b7a1b74174ba71baa1b4)) = box19941_17_gram134_run0 := by decide +kernel

private theorem box19941_17_gram134_run : box19941_17_gram132_right.bind (run row19941Orientation.signs 6 0xba71b7a1b74174ba71baa1b4) = box19941_17_gram134_run0 :=
  box19941_17_gram134_run0_eq

def box19941_17_gram134 : Tree 12 := .close 6 0xba71b7a1b74174ba71baa1b4
private theorem box19941_17_gram134_checked : box19941_17_gram134.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram132_right = true :=
  Tree.checkToFrom_close_eq box19941_17_gram134_run (by decide +kernel)

def box19941_17_gram132 : Tree 12 := .split 18 0x6052653250b16320b0736052653250b1632070b3b073b652605270b150b1b251b051b731 4 11 (57337508458918) box19941_17_gram133 box19941_17_gram134
private theorem box19941_17_gram132_checked : box19941_17_gram132.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram131_left = true :=
  Tree.checkToFrom_split_eq box19941_17_gram132_run box19941_17_gram132_left_eq box19941_17_gram132_right_eq box19941_17_gram133_checked box19941_17_gram134_checked

private def box19941_17_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram131_right.bind (run row19941Orientation.signs 32 0xb6a761b4a674b67164b06120b6a760b4a674b67164b06120b6a760b4a6536052653250b140b1b67164b063206120b6a7b0738073a65360526532a5b1a3b150b14351632074ba71baa1b487b381b370b3b073605254b170b150b1b051b731))).map Grid.toRows)
private def box19941_17_gram135_run0 : Option (Grid 12) := box19941_17_gram135_run0Rows.map Grid.ofRows
private theorem box19941_17_gram135_run0_eq : (box19941_17_gram131_right.bind (run row19941Orientation.signs 32 0xb6a761b4a674b67164b06120b6a760b4a674b67164b06120b6a760b4a6536052653250b140b1b67164b063206120b6a7b0738073a65360526532a5b1a3b150b14351632074ba71baa1b487b381b370b3b073605254b170b150b1b051b731)) = box19941_17_gram135_run0 := by decide +kernel

private def box19941_17_gram135_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram135_run0.bind (run row19941Orientation.signs 15 0xb6a761b4a674b67164b06120b6a760b4a674b67164b06120b6a760b4a653))).map Grid.toRows)
private def box19941_17_gram135_run32 : Option (Grid 12) := box19941_17_gram135_run32Rows.map Grid.ofRows
private theorem box19941_17_gram135_run32_eq : (box19941_17_gram135_run0.bind (run row19941Orientation.signs 15 0xb6a761b4a674b67164b06120b6a760b4a674b67164b06120b6a760b4a653)) = box19941_17_gram135_run32 := by decide +kernel

private theorem box19941_17_gram135_run : box19941_17_gram131_right.bind (run row19941Orientation.signs 47 0xb6a761b4a674b67164b06120b6a760b4a674b67164b06120b6a760b4a6536052653250b140b1b67164b063206120b6a7b0738073a65360526532a5b1a3b150b14351632074ba71baa1b487b381b370b3b073605254b170b150b1b051b731) = box19941_17_gram135_run32 :=
  run_from_eq row19941Orientation.signs 32 15 0xb6a761b4a674b67164b06120b6a760b4a674b67164b06120b6a760b4a6536052653250b140b1b67164b063206120b6a7b0738073a65360526532a5b1a3b150b14351632074ba71baa1b487b381b370b3b073605254b170b150b1b051b731 box19941_17_gram135_run0_eq (box19941_17_gram135_run32_eq)

private def box19941_17_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram135_run32 0 0 4 11 (57337508458918) false).map Grid.toRows)
private def box19941_17_gram135_left : Option (Grid 12) := box19941_17_gram135_leftRows.map Grid.ofRows
private theorem box19941_17_gram135_left_eq : splitChild? row19941Orientation.signs box19941_17_gram135_run32 0 0 4 11 (57337508458918) false = box19941_17_gram135_left := by decide +kernel

private def box19941_17_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_17_gram135_run32 0 0 4 11 (57337508458918) true).map Grid.toRows)
private def box19941_17_gram135_right : Option (Grid 12) := box19941_17_gram135_rightRows.map Grid.ofRows
private theorem box19941_17_gram135_right_eq : splitChild? row19941Orientation.signs box19941_17_gram135_run32 0 0 4 11 (57337508458918) true = box19941_17_gram135_right := by decide +kernel

private def box19941_17_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram135_left.bind (run row19941Orientation.signs 32 0x8094906292719761726161b49184b654978184b064b061806520b6a786949184b654b054817380735062a6b1703164b06520612071bab6a7a1b460b4a674b65454b184b064b0))).map Grid.toRows)
private def box19941_17_gram136_run0 : Option (Grid 12) := box19941_17_gram136_run0Rows.map Grid.ofRows
private theorem box19941_17_gram136_run0_eq : (box19941_17_gram135_left.bind (run row19941Orientation.signs 32 0x8094906292719761726161b49184b654978184b064b061806520b6a786949184b654b054817380735062a6b1703164b06520612071bab6a7a1b460b4a674b65454b184b064b0)) = box19941_17_gram136_run0 := by decide +kernel

private def box19941_17_gram136_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram136_run0.bind (run row19941Orientation.signs 3 0x809490629271))).map Grid.toRows)
private def box19941_17_gram136_run32 : Option (Grid 12) := box19941_17_gram136_run32Rows.map Grid.ofRows
private theorem box19941_17_gram136_run32_eq : (box19941_17_gram136_run0.bind (run row19941Orientation.signs 3 0x809490629271)) = box19941_17_gram136_run32 := by decide +kernel

private theorem box19941_17_gram136_run : box19941_17_gram135_left.bind (run row19941Orientation.signs 35 0x8094906292719761726161b49184b654978184b064b061806520b6a786949184b654b054817380735062a6b1703164b06520612071bab6a7a1b460b4a674b65454b184b064b0) = box19941_17_gram136_run32 :=
  run_from_eq row19941Orientation.signs 32 3 0x8094906292719761726161b49184b654978184b064b061806520b6a786949184b654b054817380735062a6b1703164b06520612071bab6a7a1b460b4a674b65454b184b064b0 box19941_17_gram136_run0_eq (box19941_17_gram136_run32_eq)

def box19941_17_gram136 : Tree 12 := .close 35 0x8094906292719761726161b49184b654978184b064b061806520b6a786949184b654b054817380735062a6b1703164b06520612071bab6a7a1b460b4a674b65454b184b064b0
private theorem box19941_17_gram136_checked : box19941_17_gram136.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram135_left = true :=
  Tree.checkToFrom_close_eq box19941_17_gram136_run (by decide +kernel)

private def box19941_17_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram135_right.bind (run row19941Orientation.signs 32 0x80949062927197617261618061b460b48694918481738073605264b150b19781b671b741703184b0618074ba71bab6a7a1b461b486949184a67487b381b3b07364b140b1b34184b043b0))).map Grid.toRows)
private def box19941_17_gram137_run0 : Option (Grid 12) := box19941_17_gram137_run0Rows.map Grid.ofRows
private theorem box19941_17_gram137_run0_eq : (box19941_17_gram135_right.bind (run row19941Orientation.signs 32 0x80949062927197617261618061b460b48694918481738073605264b150b19781b671b741703184b0618074ba71bab6a7a1b461b486949184a67487b381b3b07364b140b1b34184b043b0)) = box19941_17_gram137_run0 := by decide +kernel

private def box19941_17_gram137_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_17_gram137_run0.bind (run row19941Orientation.signs 5 0x80949062927197617261))).map Grid.toRows)
private def box19941_17_gram137_run32 : Option (Grid 12) := box19941_17_gram137_run32Rows.map Grid.ofRows
private theorem box19941_17_gram137_run32_eq : (box19941_17_gram137_run0.bind (run row19941Orientation.signs 5 0x80949062927197617261)) = box19941_17_gram137_run32 := by decide +kernel

private theorem box19941_17_gram137_run : box19941_17_gram135_right.bind (run row19941Orientation.signs 37 0x80949062927197617261618061b460b48694918481738073605264b150b19781b671b741703184b0618074ba71bab6a7a1b461b486949184a67487b381b3b07364b140b1b34184b043b0) = box19941_17_gram137_run32 :=
  run_from_eq row19941Orientation.signs 32 5 0x80949062927197617261618061b460b48694918481738073605264b150b19781b671b741703184b0618074ba71bab6a7a1b461b486949184a67487b381b3b07364b140b1b34184b043b0 box19941_17_gram137_run0_eq (box19941_17_gram137_run32_eq)

def box19941_17_gram137 : Tree 12 := .close 37 0x80949062927197617261618061b460b48694918481738073605264b150b19781b671b741703184b0618074ba71bab6a7a1b461b486949184a67487b381b3b07364b140b1b34184b043b0
private theorem box19941_17_gram137_checked : box19941_17_gram137.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram135_right = true :=
  Tree.checkToFrom_close_eq box19941_17_gram137_run (by decide +kernel)

def box19941_17_gram135 : Tree 12 := .split 47 0xb6a761b4a674b67164b06120b6a760b4a674b67164b06120b6a760b4a6536052653250b140b1b67164b063206120b6a7b0738073a65360526532a5b1a3b150b14351632074ba71baa1b487b381b370b3b073605254b170b150b1b051b731 4 11 (57337508458918) box19941_17_gram136 box19941_17_gram137
private theorem box19941_17_gram135_checked : box19941_17_gram135.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram131_right = true :=
  Tree.checkToFrom_split_eq box19941_17_gram135_run box19941_17_gram135_left_eq box19941_17_gram135_right_eq box19941_17_gram136_checked box19941_17_gram137_checked

def box19941_17_gram131 : Tree 12 := .split 6 0x70818173b073708187b381b3 1 11 (80379861973070) box19941_17_gram132 box19941_17_gram135
private theorem box19941_17_gram131_checked : box19941_17_gram131.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram127_right = true :=
  Tree.checkToFrom_split_eq box19941_17_gram131_run box19941_17_gram131_left_eq box19941_17_gram131_right_eq box19941_17_gram132_checked box19941_17_gram135_checked

def box19941_17_gram127 : Tree 12 := .split 1 0x74ba 3 11 (-129419768667171) box19941_17_gram128 box19941_17_gram131
private theorem box19941_17_gram127_checked : box19941_17_gram127.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram115_right = true :=
  Tree.checkToFrom_split_eq box19941_17_gram127_run box19941_17_gram127_left_eq box19941_17_gram127_right_eq box19941_17_gram128_checked box19941_17_gram131_checked

def box19941_17_gram115 : Tree 12 := .split 1 0xb652 4 11 (45816331701842) box19941_17_gram116 box19941_17_gram127
theorem box19941_17_gram115_checked : box19941_17_gram115.checkToFrom row19941Orientation.signs (fun _ => false) box19941_17_gram114_left = true :=
  Tree.checkToFrom_split_eq box19941_17_gram115_run box19941_17_gram115_left_eq box19941_17_gram115_right_eq box19941_17_gram116_checked box19941_17_gram127_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
