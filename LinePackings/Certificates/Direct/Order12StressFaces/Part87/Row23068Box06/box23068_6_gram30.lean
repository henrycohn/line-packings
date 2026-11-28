module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box06.Bounds

/-! # Gram checks for row 23068 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23068_6_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_6_gram0_right.bind (run row23068Orientation.signs 9 0x502121303210215332102153ba8121303210))).map Grid.toRows)
private def box23068_6_gram30_run0 : Option (Grid 12) := box23068_6_gram30_run0Rows.map Grid.ofRows
private theorem box23068_6_gram30_run0_eq : (box23068_6_gram0_right.bind (run row23068Orientation.signs 9 0x502121303210215332102153ba8121303210)) = box23068_6_gram30_run0 := by decide +kernel

private theorem box23068_6_gram30_run : box23068_6_gram0_right.bind (run row23068Orientation.signs 9 0x502121303210215332102153ba8121303210) = box23068_6_gram30_run0 :=
  box23068_6_gram30_run0_eq

private def box23068_6_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_6_gram30_run0 0 0 0 5 (163333357309394) false).map Grid.toRows)
private def box23068_6_gram30_left : Option (Grid 12) := box23068_6_gram30_leftRows.map Grid.ofRows
private theorem box23068_6_gram30_left_eq : splitChild? row23068Orientation.signs box23068_6_gram30_run0 0 0 0 5 (163333357309394) false = box23068_6_gram30_left := by decide +kernel

private def box23068_6_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_6_gram30_run0 0 0 0 5 (163333357309394) true).map Grid.toRows)
private def box23068_6_gram30_right : Option (Grid 12) := box23068_6_gram30_rightRows.map Grid.ofRows
private theorem box23068_6_gram30_right_eq : splitChild? row23068Orientation.signs box23068_6_gram30_run0 0 0 0 5 (163333357309394) true = box23068_6_gram30_right := by decide +kernel

private def box23068_6_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_6_gram30_left.bind (run row23068Orientation.signs 21 0x325121305320321021533251532121502130532032105021215021303210502121502130321050212150))).map Grid.toRows)
private def box23068_6_gram31_run0 : Option (Grid 12) := box23068_6_gram31_run0Rows.map Grid.ofRows
private theorem box23068_6_gram31_run0_eq : (box23068_6_gram30_left.bind (run row23068Orientation.signs 21 0x325121305320321021533251532121502130532032105021215021303210502121502130321050212150)) = box23068_6_gram31_run0 := by decide +kernel

private theorem box23068_6_gram31_run : box23068_6_gram30_left.bind (run row23068Orientation.signs 21 0x325121305320321021533251532121502130532032105021215021303210502121502130321050212150) = box23068_6_gram31_run0 :=
  box23068_6_gram31_run0_eq

def box23068_6_gram31 : Tree 12 := .close 21 0x325121305320321021533251532121502130532032105021215021303210502121502130321050212150
private theorem box23068_6_gram31_checked : box23068_6_gram31.checkToFrom row23068Orientation.signs (fun _ => false) box23068_6_gram30_left = true :=
  Tree.checkToFrom_close_eq box23068_6_gram31_run (by decide +kernel)

private theorem box23068_6_gram32_run : box23068_6_gram30_right.bind (run row23068Orientation.signs 0 0x0) = box23068_6_gram30_right :=
  run_from_zero row23068Orientation.signs 0 box23068_6_gram30_right

private def box23068_6_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_6_gram30_right 0 0 1 11 (110324935870552) false).map Grid.toRows)
private def box23068_6_gram32_left : Option (Grid 12) := box23068_6_gram32_leftRows.map Grid.ofRows
private theorem box23068_6_gram32_left_eq : splitChild? row23068Orientation.signs box23068_6_gram30_right 0 0 1 11 (110324935870552) false = box23068_6_gram32_left := by decide +kernel

private def box23068_6_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_6_gram30_right 0 0 1 11 (110324935870552) true).map Grid.toRows)
private def box23068_6_gram32_right : Option (Grid 12) := box23068_6_gram32_rightRows.map Grid.ofRows
private theorem box23068_6_gram32_right_eq : splitChild? row23068Orientation.signs box23068_6_gram30_right 0 0 1 11 (110324935870552) true = box23068_6_gram32_right := by decide +kernel

private def box23068_6_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_6_gram32_left.bind (run row23068Orientation.signs 2 0x805185b1))).map Grid.toRows)
private def box23068_6_gram33_run0 : Option (Grid 12) := box23068_6_gram33_run0Rows.map Grid.ofRows
private theorem box23068_6_gram33_run0_eq : (box23068_6_gram32_left.bind (run row23068Orientation.signs 2 0x805185b1)) = box23068_6_gram33_run0 := by decide +kernel

private theorem box23068_6_gram33_run : box23068_6_gram32_left.bind (run row23068Orientation.signs 2 0x805185b1) = box23068_6_gram33_run0 :=
  box23068_6_gram33_run0_eq

private def box23068_6_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_6_gram33_run0 0 0 0 5 (184853645898218) false).map Grid.toRows)
private def box23068_6_gram33_left : Option (Grid 12) := box23068_6_gram33_leftRows.map Grid.ofRows
private theorem box23068_6_gram33_left_eq : splitChild? row23068Orientation.signs box23068_6_gram33_run0 0 0 0 5 (184853645898218) false = box23068_6_gram33_left := by decide +kernel

private def box23068_6_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_6_gram33_run0 0 0 0 5 (184853645898218) true).map Grid.toRows)
private def box23068_6_gram33_right : Option (Grid 12) := box23068_6_gram33_rightRows.map Grid.ofRows
private theorem box23068_6_gram33_right_eq : splitChild? row23068Orientation.signs box23068_6_gram33_run0 0 0 0 5 (184853645898218) true = box23068_6_gram33_right := by decide +kernel

private def box23068_6_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_6_gram33_left.bind (run row23068Orientation.signs 25 0x9260213032102153b75260527632213065103210635260527532b25121306510321061b02130321061b5b051805121505310))).map Grid.toRows)
private def box23068_6_gram34_run0 : Option (Grid 12) := box23068_6_gram34_run0Rows.map Grid.ofRows
private theorem box23068_6_gram34_run0_eq : (box23068_6_gram33_left.bind (run row23068Orientation.signs 25 0x9260213032102153b75260527632213065103210635260527532b25121306510321061b02130321061b5b051805121505310)) = box23068_6_gram34_run0 := by decide +kernel

private theorem box23068_6_gram34_run : box23068_6_gram33_left.bind (run row23068Orientation.signs 25 0x9260213032102153b75260527632213065103210635260527532b25121306510321061b02130321061b5b051805121505310) = box23068_6_gram34_run0 :=
  box23068_6_gram34_run0_eq

private def box23068_6_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_6_gram34_run0 0 0 1 11 (95723369167847) false).map Grid.toRows)
private def box23068_6_gram34_left : Option (Grid 12) := box23068_6_gram34_leftRows.map Grid.ofRows
private theorem box23068_6_gram34_left_eq : splitChild? row23068Orientation.signs box23068_6_gram34_run0 0 0 1 11 (95723369167847) false = box23068_6_gram34_left := by decide +kernel

private def box23068_6_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_6_gram34_run0 0 0 1 11 (95723369167847) true).map Grid.toRows)
private def box23068_6_gram34_right : Option (Grid 12) := box23068_6_gram34_rightRows.map Grid.ofRows
private theorem box23068_6_gram34_right_eq : splitChild? row23068Orientation.signs box23068_6_gram34_run0 0 0 1 11 (95723369167847) true = box23068_6_gram34_right := by decide +kernel

private def box23068_6_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_6_gram34_left.bind (run row23068Orientation.signs 32 0xb7a87194709474b1ba71b751b7a8719474b1ba71b751b7a8719474b1ba71b751b7a8719474b1ba71b751b7a8719474b1ba71b751b460b7a87194a18474b154b1ba718461b75164908430b7a8719474b1ba714061b75164904390b460b7a87194a18474b1ba7184614061b7516490b4607194a18474607640843086b1406191b061b0b960b7a861b58753805375327132703285b1b05121303210))).map Grid.toRows)
private def box23068_6_gram35_run0 : Option (Grid 12) := box23068_6_gram35_run0Rows.map Grid.ofRows
private theorem box23068_6_gram35_run0_eq : (box23068_6_gram34_left.bind (run row23068Orientation.signs 32 0xb7a87194709474b1ba71b751b7a8719474b1ba71b751b7a8719474b1ba71b751b7a8719474b1ba71b751b7a8719474b1ba71b751b460b7a87194a18474b154b1ba718461b75164908430b7a8719474b1ba714061b75164904390b460b7a87194a18474b1ba7184614061b7516490b4607194a18474607640843086b1406191b061b0b960b7a861b58753805375327132703285b1b05121303210)) = box23068_6_gram35_run0 := by decide +kernel

private def box23068_6_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_6_gram35_run0.bind (run row23068Orientation.signs 32 0xb7a87194709474b1ba71b751b7a8719474b1ba71b751b7a8719474b1ba71b751b7a8719474b1ba71b751b7a8719474b1ba71b751b460b7a87194a18474b154b1ba718461b75164908430b7a8719474b1ba714061b75164904390))).map Grid.toRows)
private def box23068_6_gram35_run32 : Option (Grid 12) := box23068_6_gram35_run32Rows.map Grid.ofRows
private theorem box23068_6_gram35_run32_eq : (box23068_6_gram35_run0.bind (run row23068Orientation.signs 32 0xb7a87194709474b1ba71b751b7a8719474b1ba71b751b7a8719474b1ba71b751b7a8719474b1ba71b751b7a8719474b1ba71b751b460b7a87194a18474b154b1ba718461b75164908430b7a8719474b1ba714061b75164904390)) = box23068_6_gram35_run32 := by decide +kernel

private def box23068_6_gram35_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_6_gram35_run32.bind (run row23068Orientation.signs 13 0xb7a87194709474b1ba71b751b7a8719474b1ba71b751b7a87194))).map Grid.toRows)
private def box23068_6_gram35_run64 : Option (Grid 12) := box23068_6_gram35_run64Rows.map Grid.ofRows
private theorem box23068_6_gram35_run64_eq : (box23068_6_gram35_run32.bind (run row23068Orientation.signs 13 0xb7a87194709474b1ba71b751b7a8719474b1ba71b751b7a87194)) = box23068_6_gram35_run64 := by decide +kernel

private theorem box23068_6_gram35_run : box23068_6_gram34_left.bind (run row23068Orientation.signs 77 0xb7a87194709474b1ba71b751b7a8719474b1ba71b751b7a8719474b1ba71b751b7a8719474b1ba71b751b7a8719474b1ba71b751b460b7a87194a18474b154b1ba718461b75164908430b7a8719474b1ba714061b75164904390b460b7a87194a18474b1ba7184614061b7516490b4607194a18474607640843086b1406191b061b0b960b7a861b58753805375327132703285b1b05121303210) = box23068_6_gram35_run64 :=
  run_from_eq row23068Orientation.signs 32 45 0xb7a87194709474b1ba71b751b7a8719474b1ba71b751b7a8719474b1ba71b751b7a8719474b1ba71b751b7a8719474b1ba71b751b460b7a87194a18474b154b1ba718461b75164908430b7a8719474b1ba714061b75164904390b460b7a87194a18474b1ba7184614061b7516490b4607194a18474607640843086b1406191b061b0b960b7a861b58753805375327132703285b1b05121303210 box23068_6_gram35_run0_eq (run_from_eq row23068Orientation.signs 32 13 0xb7a87194709474b1ba71b751b7a8719474b1ba71b751b7a8719474b1ba71b751b7a8719474b1ba71b751b7a8719474b1ba71b751b460b7a87194a18474b154b1ba718461b75164908430b7a8719474b1ba714061b75164904390 box23068_6_gram35_run32_eq (box23068_6_gram35_run64_eq))

private def box23068_6_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_6_gram35_run64 0 0 0 5 (174093501603806) false).map Grid.toRows)
private def box23068_6_gram35_left : Option (Grid 12) := box23068_6_gram35_leftRows.map Grid.ofRows
private theorem box23068_6_gram35_left_eq : splitChild? row23068Orientation.signs box23068_6_gram35_run64 0 0 0 5 (174093501603806) false = box23068_6_gram35_left := by decide +kernel

private def box23068_6_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_6_gram35_run64 0 0 0 5 (174093501603806) true).map Grid.toRows)
private def box23068_6_gram35_right : Option (Grid 12) := box23068_6_gram35_rightRows.map Grid.ofRows
private theorem box23068_6_gram35_right_eq : splitChild? row23068Orientation.signs box23068_6_gram35_run64 0 0 0 5 (174093501603806) true = box23068_6_gram35_right := by decide +kernel

private def box23068_6_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_6_gram35_left.bind (run row23068Orientation.signs 32 0x71a881b585a4a174a57354738753a5327532a581846143514321749064907450213043103210a3b84297a1b47194709475327132703286b174b154b1ba714061b751923161b0b460926021303210b7a871948753605275327132b351b051b3217450325021505310))).map Grid.toRows)
private def box23068_6_gram36_run0 : Option (Grid 12) := box23068_6_gram36_run0Rows.map Grid.ofRows
private theorem box23068_6_gram36_run0_eq : (box23068_6_gram35_left.bind (run row23068Orientation.signs 32 0x71a881b585a4a174a57354738753a5327532a581846143514321749064907450213043103210a3b84297a1b47194709475327132703286b174b154b1ba714061b751923161b0b460926021303210b7a871948753605275327132b351b051b3217450325021505310)) = box23068_6_gram36_run0 := by decide +kernel

private def box23068_6_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_6_gram36_run0.bind (run row23068Orientation.signs 20 0x71a881b585a4a174a57354738753a5327532a581846143514321749064907450213043103210a3b8))).map Grid.toRows)
private def box23068_6_gram36_run32 : Option (Grid 12) := box23068_6_gram36_run32Rows.map Grid.ofRows
private theorem box23068_6_gram36_run32_eq : (box23068_6_gram36_run0.bind (run row23068Orientation.signs 20 0x71a881b585a4a174a57354738753a5327532a581846143514321749064907450213043103210a3b8)) = box23068_6_gram36_run32 := by decide +kernel

private theorem box23068_6_gram36_run : box23068_6_gram35_left.bind (run row23068Orientation.signs 52 0x71a881b585a4a174a57354738753a5327532a581846143514321749064907450213043103210a3b84297a1b47194709475327132703286b174b154b1ba714061b751923161b0b460926021303210b7a871948753605275327132b351b051b3217450325021505310) = box23068_6_gram36_run32 :=
  run_from_eq row23068Orientation.signs 32 20 0x71a881b585a4a174a57354738753a5327532a581846143514321749064907450213043103210a3b84297a1b47194709475327132703286b174b154b1ba714061b751923161b0b460926021303210b7a871948753605275327132b351b051b3217450325021505310 box23068_6_gram36_run0_eq (box23068_6_gram36_run32_eq)

def box23068_6_gram36 : Tree 12 := .close 52 0x71a881b585a4a174a57354738753a5327532a581846143514321749064907450213043103210a3b84297a1b47194709475327132703286b174b154b1ba714061b751923161b0b460926021303210b7a871948753605275327132b351b051b3217450325021505310
private theorem box23068_6_gram36_checked : box23068_6_gram36.checkToFrom row23068Orientation.signs (fun _ => false) box23068_6_gram35_left = true :=
  Tree.checkToFrom_close_eq box23068_6_gram36_run (by decide +kernel)

private def box23068_6_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_6_gram35_right.bind (run row23068Orientation.signs 32 0x325442a3a2734273745343a2753254b143717321b4604250a3b8429771a4a273a13274b154b1ba71b7514351405143b0b460a3b8b7a8a1b4719487a3a27387537532713274b154b1ba714061b751923161b0b490b9603210a3b8b7a8719487537532713274b1ba71b751b351b051325021505310))).map Grid.toRows)
private def box23068_6_gram37_run0 : Option (Grid 12) := box23068_6_gram37_run0Rows.map Grid.ofRows
private theorem box23068_6_gram37_run0_eq : (box23068_6_gram35_right.bind (run row23068Orientation.signs 32 0x325442a3a2734273745343a2753254b143717321b4604250a3b8429771a4a273a13274b154b1ba71b7514351405143b0b460a3b8b7a8a1b4719487a3a27387537532713274b154b1ba714061b751923161b0b490b9603210a3b8b7a8719487537532713274b1ba71b751b351b051325021505310)) = box23068_6_gram37_run0 := by decide +kernel

private def box23068_6_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_6_gram37_run0.bind (run row23068Orientation.signs 26 0x325442a3a2734273745343a2753254b143717321b4604250a3b8429771a4a273a13274b154b1ba71b7514351405143b0b460a3b8))).map Grid.toRows)
private def box23068_6_gram37_run32 : Option (Grid 12) := box23068_6_gram37_run32Rows.map Grid.ofRows
private theorem box23068_6_gram37_run32_eq : (box23068_6_gram37_run0.bind (run row23068Orientation.signs 26 0x325442a3a2734273745343a2753254b143717321b4604250a3b8429771a4a273a13274b154b1ba71b7514351405143b0b460a3b8)) = box23068_6_gram37_run32 := by decide +kernel

private theorem box23068_6_gram37_run : box23068_6_gram35_right.bind (run row23068Orientation.signs 58 0x325442a3a2734273745343a2753254b143717321b4604250a3b8429771a4a273a13274b154b1ba71b7514351405143b0b460a3b8b7a8a1b4719487a3a27387537532713274b154b1ba714061b751923161b0b490b9603210a3b8b7a8719487537532713274b1ba71b751b351b051325021505310) = box23068_6_gram37_run32 :=
  run_from_eq row23068Orientation.signs 32 26 0x325442a3a2734273745343a2753254b143717321b4604250a3b8429771a4a273a13274b154b1ba71b7514351405143b0b460a3b8b7a8a1b4719487a3a27387537532713274b154b1ba714061b751923161b0b490b9603210a3b8b7a8719487537532713274b1ba71b751b351b051325021505310 box23068_6_gram37_run0_eq (box23068_6_gram37_run32_eq)

def box23068_6_gram37 : Tree 12 := .close 58 0x325442a3a2734273745343a2753254b143717321b4604250a3b8429771a4a273a13274b154b1ba71b7514351405143b0b460a3b8b7a8a1b4719487a3a27387537532713274b154b1ba714061b751923161b0b490b9603210a3b8b7a8719487537532713274b1ba71b751b351b051325021505310
private theorem box23068_6_gram37_checked : box23068_6_gram37.checkToFrom row23068Orientation.signs (fun _ => false) box23068_6_gram35_right = true :=
  Tree.checkToFrom_close_eq box23068_6_gram37_run (by decide +kernel)

def box23068_6_gram35 : Tree 12 := .split 77 0xb7a87194709474b1ba71b751b7a8719474b1ba71b751b7a8719474b1ba71b751b7a8719474b1ba71b751b7a8719474b1ba71b751b460b7a87194a18474b154b1ba718461b75164908430b7a8719474b1ba714061b75164904390b460b7a87194a18474b1ba7184614061b7516490b4607194a18474607640843086b1406191b061b0b960b7a861b58753805375327132703285b1b05121303210 0 5 (174093501603806) box23068_6_gram36 box23068_6_gram37
private theorem box23068_6_gram35_checked : box23068_6_gram35.checkToFrom row23068Orientation.signs (fun _ => false) box23068_6_gram34_left = true :=
  Tree.checkToFrom_split_eq box23068_6_gram35_run box23068_6_gram35_left_eq box23068_6_gram35_right_eq box23068_6_gram36_checked box23068_6_gram37_checked

private def box23068_6_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_6_gram34_right.bind (run row23068Orientation.signs 32 0x4297719474b1b751719474b1b740709474b1b751a1b4719474515470b460a5b8b7a871947094ba714061b751745164905470b7a871947094a18454b1ba7184614061b75192316490b46074508430b7a871947094a1848753805386b185b154b1406161b06490b4609160843081b561b5b732753271327032ba81b351b251b05161b074603210))).map Grid.toRows)
private def box23068_6_gram38_run0 : Option (Grid 12) := box23068_6_gram38_run0Rows.map Grid.ofRows
private theorem box23068_6_gram38_run0_eq : (box23068_6_gram34_right.bind (run row23068Orientation.signs 32 0x4297719474b1b751719474b1b740709474b1b751a1b4719474515470b460a5b8b7a871947094ba714061b751745164905470b7a871947094a18454b1ba7184614061b75192316490b46074508430b7a871947094a1848753805386b185b154b1406161b06490b4609160843081b561b5b732753271327032ba81b351b251b05161b074603210)) = box23068_6_gram38_run0 := by decide +kernel

private def box23068_6_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_6_gram38_run0.bind (run row23068Orientation.signs 32 0x4297719474b1b751719474b1b740709474b1b751a1b4719474515470b460a5b8b7a871947094ba714061b751745164905470b7a871947094a18454b1ba7184614061b7519231))).map Grid.toRows)
private def box23068_6_gram38_run32 : Option (Grid 12) := box23068_6_gram38_run32Rows.map Grid.ofRows
private theorem box23068_6_gram38_run32_eq : (box23068_6_gram38_run0.bind (run row23068Orientation.signs 32 0x4297719474b1b751719474b1b740709474b1b751a1b4719474515470b460a5b8b7a871947094ba714061b751745164905470b7a871947094a18454b1ba7184614061b7519231)) = box23068_6_gram38_run32 := by decide +kernel

private def box23068_6_gram38_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_6_gram38_run32.bind (run row23068Orientation.signs 3 0x4297719474b1))).map Grid.toRows)
private def box23068_6_gram38_run64 : Option (Grid 12) := box23068_6_gram38_run64Rows.map Grid.ofRows
private theorem box23068_6_gram38_run64_eq : (box23068_6_gram38_run32.bind (run row23068Orientation.signs 3 0x4297719474b1)) = box23068_6_gram38_run64 := by decide +kernel

private theorem box23068_6_gram38_run : box23068_6_gram34_right.bind (run row23068Orientation.signs 67 0x4297719474b1b751719474b1b740709474b1b751a1b4719474515470b460a5b8b7a871947094ba714061b751745164905470b7a871947094a18454b1ba7184614061b75192316490b46074508430b7a871947094a1848753805386b185b154b1406161b06490b4609160843081b561b5b732753271327032ba81b351b251b05161b074603210) = box23068_6_gram38_run64 :=
  run_from_eq row23068Orientation.signs 32 35 0x4297719474b1b751719474b1b740709474b1b751a1b4719474515470b460a5b8b7a871947094ba714061b751745164905470b7a871947094a18454b1ba7184614061b75192316490b46074508430b7a871947094a1848753805386b185b154b1406161b06490b4609160843081b561b5b732753271327032ba81b351b251b05161b074603210 box23068_6_gram38_run0_eq (run_from_eq row23068Orientation.signs 32 3 0x4297719474b1b751719474b1b740709474b1b751a1b4719474515470b460a5b8b7a871947094ba714061b751745164905470b7a871947094a18454b1ba7184614061b7519231 box23068_6_gram38_run32_eq (box23068_6_gram38_run64_eq))

private def box23068_6_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_6_gram38_run64 0 0 0 5 (174093501603806) false).map Grid.toRows)
private def box23068_6_gram38_left : Option (Grid 12) := box23068_6_gram38_leftRows.map Grid.ofRows
private theorem box23068_6_gram38_left_eq : splitChild? row23068Orientation.signs box23068_6_gram38_run64 0 0 0 5 (174093501603806) false = box23068_6_gram38_left := by decide +kernel

private def box23068_6_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_6_gram38_run64 0 0 0 5 (174093501603806) true).map Grid.toRows)
private def box23068_6_gram38_right : Option (Grid 12) := box23068_6_gram38_rightRows.map Grid.ofRows
private theorem box23068_6_gram38_right_eq : splitChild? row23068Orientation.signs box23068_6_gram38_run64 0 0 0 5 (174093501603806) true = box23068_6_gram38_right := by decide +kernel

private def box23068_6_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_6_gram38_left.bind (run row23068Orientation.signs 32 0x71ba71a881a7a1b57194a17487a3a573875374627532713276b142b1ba71b751b251732161b0b4607640213071203210a3b8b7a84297719470948753605275327032ba71b751b351b05140519231749054707450325021505310))).map Grid.toRows)
private def box23068_6_gram39_run0 : Option (Grid 12) := box23068_6_gram39_run0Rows.map Grid.ofRows
private theorem box23068_6_gram39_run0_eq : (box23068_6_gram38_left.bind (run row23068Orientation.signs 32 0x71ba71a881a7a1b57194a17487a3a573875374627532713276b142b1ba71b751b251732161b0b4607640213071203210a3b8b7a84297719470948753605275327032ba71b751b351b05140519231749054707450325021505310)) = box23068_6_gram39_run0 := by decide +kernel

private def box23068_6_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_6_gram39_run0.bind (run row23068Orientation.signs 13 0x71ba71a881a7a1b57194a17487a3a573875374627532713276b1))).map Grid.toRows)
private def box23068_6_gram39_run32 : Option (Grid 12) := box23068_6_gram39_run32Rows.map Grid.ofRows
private theorem box23068_6_gram39_run32_eq : (box23068_6_gram39_run0.bind (run row23068Orientation.signs 13 0x71ba71a881a7a1b57194a17487a3a573875374627532713276b1)) = box23068_6_gram39_run32 := by decide +kernel

private theorem box23068_6_gram39_run : box23068_6_gram38_left.bind (run row23068Orientation.signs 45 0x71ba71a881a7a1b57194a17487a3a573875374627532713276b142b1ba71b751b251732161b0b4607640213071203210a3b8b7a84297719470948753605275327032ba71b751b351b05140519231749054707450325021505310) = box23068_6_gram39_run32 :=
  run_from_eq row23068Orientation.signs 32 13 0x71ba71a881a7a1b57194a17487a3a573875374627532713276b142b1ba71b751b251732161b0b4607640213071203210a3b8b7a84297719470948753605275327032ba71b751b351b05140519231749054707450325021505310 box23068_6_gram39_run0_eq (box23068_6_gram39_run32_eq)

def box23068_6_gram39 : Tree 12 := .close 45 0x71ba71a881a7a1b57194a17487a3a573875374627532713276b142b1ba71b751b251732161b0b4607640213071203210a3b8b7a84297719470948753605275327032ba71b751b351b05140519231749054707450325021505310
private theorem box23068_6_gram39_checked : box23068_6_gram39.checkToFrom row23068Orientation.signs (fun _ => false) box23068_6_gram38_left = true :=
  Tree.checkToFrom_close_eq box23068_6_gram39_run (by decide +kernel)

private def box23068_6_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_6_gram38_right.bind (run row23068Orientation.signs 32 0x71a4a1747462713242317621732176b064907640a1b5437571947094a57354734273a5327532713270324371b7514051432161b0749054703210a3b87194709442737453753271327032ba71b751b3514351b05154707450325021505310))).map Grid.toRows)
private def box23068_6_gram40_run0 : Option (Grid 12) := box23068_6_gram40_run0Rows.map Grid.ofRows
private theorem box23068_6_gram40_run0_eq : (box23068_6_gram38_right.bind (run row23068Orientation.signs 32 0x71a4a1747462713242317621732176b064907640a1b5437571947094a57354734273a5327532713270324371b7514051432161b0749054703210a3b87194709442737453753271327032ba71b751b3514351b05154707450325021505310)) = box23068_6_gram40_run0 := by decide +kernel

private def box23068_6_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_6_gram40_run0.bind (run row23068Orientation.signs 15 0x71a4a1747462713242317621732176b064907640a1b5437571947094a573))).map Grid.toRows)
private def box23068_6_gram40_run32 : Option (Grid 12) := box23068_6_gram40_run32Rows.map Grid.ofRows
private theorem box23068_6_gram40_run32_eq : (box23068_6_gram40_run0.bind (run row23068Orientation.signs 15 0x71a4a1747462713242317621732176b064907640a1b5437571947094a573)) = box23068_6_gram40_run32 := by decide +kernel

private theorem box23068_6_gram40_run : box23068_6_gram38_right.bind (run row23068Orientation.signs 47 0x71a4a1747462713242317621732176b064907640a1b5437571947094a57354734273a5327532713270324371b7514051432161b0749054703210a3b87194709442737453753271327032ba71b751b3514351b05154707450325021505310) = box23068_6_gram40_run32 :=
  run_from_eq row23068Orientation.signs 32 15 0x71a4a1747462713242317621732176b064907640a1b5437571947094a57354734273a5327532713270324371b7514051432161b0749054703210a3b87194709442737453753271327032ba71b751b3514351b05154707450325021505310 box23068_6_gram40_run0_eq (box23068_6_gram40_run32_eq)

def box23068_6_gram40 : Tree 12 := .close 47 0x71a4a1747462713242317621732176b064907640a1b5437571947094a57354734273a5327532713270324371b7514051432161b0749054703210a3b87194709442737453753271327032ba71b751b3514351b05154707450325021505310
private theorem box23068_6_gram40_checked : box23068_6_gram40.checkToFrom row23068Orientation.signs (fun _ => false) box23068_6_gram38_right = true :=
  Tree.checkToFrom_close_eq box23068_6_gram40_run (by decide +kernel)

def box23068_6_gram38 : Tree 12 := .split 67 0x4297719474b1b751719474b1b740709474b1b751a1b4719474515470b460a5b8b7a871947094ba714061b751745164905470b7a871947094a18454b1ba7184614061b75192316490b46074508430b7a871947094a1848753805386b185b154b1406161b06490b4609160843081b561b5b732753271327032ba81b351b251b05161b074603210 0 5 (174093501603806) box23068_6_gram39 box23068_6_gram40
private theorem box23068_6_gram38_checked : box23068_6_gram38.checkToFrom row23068Orientation.signs (fun _ => false) box23068_6_gram34_right = true :=
  Tree.checkToFrom_split_eq box23068_6_gram38_run box23068_6_gram38_left_eq box23068_6_gram38_right_eq box23068_6_gram39_checked box23068_6_gram40_checked

def box23068_6_gram34 : Tree 12 := .split 25 0x9260213032102153b75260527632213065103210635260527532b25121306510321061b02130321061b5b051805121505310 1 11 (95723369167847) box23068_6_gram35 box23068_6_gram38
private theorem box23068_6_gram34_checked : box23068_6_gram34.checkToFrom row23068Orientation.signs (fun _ => false) box23068_6_gram33_left = true :=
  Tree.checkToFrom_split_eq box23068_6_gram34_run box23068_6_gram34_left_eq box23068_6_gram34_right_eq box23068_6_gram35_checked box23068_6_gram38_checked

private def box23068_6_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_6_gram33_right.bind (run row23068Orientation.signs 8 0x71327032321021533210215321505310))).map Grid.toRows)
private def box23068_6_gram41_run0 : Option (Grid 12) := box23068_6_gram41_run0Rows.map Grid.ofRows
private theorem box23068_6_gram41_run0_eq : (box23068_6_gram33_right.bind (run row23068Orientation.signs 8 0x71327032321021533210215321505310)) = box23068_6_gram41_run0 := by decide +kernel

private theorem box23068_6_gram41_run : box23068_6_gram33_right.bind (run row23068Orientation.signs 8 0x71327032321021533210215321505310) = box23068_6_gram41_run0 :=
  box23068_6_gram41_run0_eq

private def box23068_6_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_6_gram41_run0 0 0 1 11 (95723369167847) false).map Grid.toRows)
private def box23068_6_gram41_left : Option (Grid 12) := box23068_6_gram41_leftRows.map Grid.ofRows
private theorem box23068_6_gram41_left_eq : splitChild? row23068Orientation.signs box23068_6_gram41_run0 0 0 1 11 (95723369167847) false = box23068_6_gram41_left := by decide +kernel

private def box23068_6_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_6_gram41_run0 0 0 1 11 (95723369167847) true).map Grid.toRows)
private def box23068_6_gram41_right : Option (Grid 12) := box23068_6_gram41_rightRows.map Grid.ofRows
private theorem box23068_6_gram41_right_eq : splitChild? row23068Orientation.signs box23068_6_gram41_run0 0 0 1 11 (95723369167847) true = box23068_6_gram41_right := by decide +kernel

private def box23068_6_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_6_gram41_left.bind (run row23068Orientation.signs 17 0x71947460763263526510a18454b1b78191b061b0b960b460843061b5875385b1b051))).map Grid.toRows)
private def box23068_6_gram42_run0 : Option (Grid 12) := box23068_6_gram42_run0Rows.map Grid.ofRows
private theorem box23068_6_gram42_run0_eq : (box23068_6_gram41_left.bind (run row23068Orientation.signs 17 0x71947460763263526510a18454b1b78191b061b0b960b460843061b5875385b1b051)) = box23068_6_gram42_run0 := by decide +kernel

private theorem box23068_6_gram42_run : box23068_6_gram41_left.bind (run row23068Orientation.signs 17 0x71947460763263526510a18454b1b78191b061b0b960b460843061b5875385b1b051) = box23068_6_gram42_run0 :=
  box23068_6_gram42_run0_eq

private def box23068_6_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_6_gram42_run0 0 0 0 5 (195613790192630) false).map Grid.toRows)
private def box23068_6_gram42_left : Option (Grid 12) := box23068_6_gram42_leftRows.map Grid.ofRows
private theorem box23068_6_gram42_left_eq : splitChild? row23068Orientation.signs box23068_6_gram42_run0 0 0 0 5 (195613790192630) false = box23068_6_gram42_left := by decide +kernel

private def box23068_6_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_6_gram42_run0 0 0 0 5 (195613790192630) true).map Grid.toRows)
private def box23068_6_gram42_right : Option (Grid 12) := box23068_6_gram42_rightRows.map Grid.ofRows
private theorem box23068_6_gram42_right_eq : splitChild? row23068Orientation.signs box23068_6_gram42_run0 0 0 0 5 (195613790192630) true = box23068_6_gram42_right := by decide +kernel

private def box23068_6_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_6_gram42_left.bind (run row23068Orientation.signs 32 0x42a3a2734253a24343a2a3424231732143214390a3b871945473a27342737453753254b1ba714371b75143514051732143b0b4904390b960b460a3b8b7a842977194a184605284b174b154b1ba71b7514051b490b960b4606510b7a87194a184875360527532713284b174b154b1ba71b75165b061b0b490b46084303210b753b7327532713280b1b351b251b0519231325021505310))).map Grid.toRows)
private def box23068_6_gram43_run0 : Option (Grid 12) := box23068_6_gram43_run0Rows.map Grid.ofRows
private theorem box23068_6_gram43_run0_eq : (box23068_6_gram42_left.bind (run row23068Orientation.signs 32 0x42a3a2734253a24343a2a3424231732143214390a3b871945473a27342737453753254b1ba714371b75143514051732143b0b4904390b960b460a3b8b7a842977194a184605284b174b154b1ba71b7514051b490b960b4606510b7a87194a184875360527532713284b174b154b1ba71b75165b061b0b490b46084303210b753b7327532713280b1b351b251b0519231325021505310)) = box23068_6_gram43_run0 := by decide +kernel

private def box23068_6_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_6_gram43_run0.bind (run row23068Orientation.signs 32 0x42a3a2734253a24343a2a3424231732143214390a3b871945473a27342737453753254b1ba714371b75143514051732143b0b4904390b960b460a3b8b7a842977194a184605284b174b154b1ba71b7514051b490b960))).map Grid.toRows)
private def box23068_6_gram43_run32 : Option (Grid 12) := box23068_6_gram43_run32Rows.map Grid.ofRows
private theorem box23068_6_gram43_run32_eq : (box23068_6_gram43_run0.bind (run row23068Orientation.signs 32 0x42a3a2734253a24343a2a3424231732143214390a3b871945473a27342737453753254b1ba714371b75143514051732143b0b4904390b960b460a3b8b7a842977194a184605284b174b154b1ba71b7514051b490b960)) = box23068_6_gram43_run32 := by decide +kernel

private def box23068_6_gram43_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_6_gram43_run32.bind (run row23068Orientation.signs 11 0x42a3a2734253a24343a2a3424231732143214390a3b8))).map Grid.toRows)
private def box23068_6_gram43_run64 : Option (Grid 12) := box23068_6_gram43_run64Rows.map Grid.ofRows
private theorem box23068_6_gram43_run64_eq : (box23068_6_gram43_run32.bind (run row23068Orientation.signs 11 0x42a3a2734253a24343a2a3424231732143214390a3b8)) = box23068_6_gram43_run64 := by decide +kernel

private theorem box23068_6_gram43_run : box23068_6_gram42_left.bind (run row23068Orientation.signs 75 0x42a3a2734253a24343a2a3424231732143214390a3b871945473a27342737453753254b1ba714371b75143514051732143b0b4904390b960b460a3b8b7a842977194a184605284b174b154b1ba71b7514051b490b960b4606510b7a87194a184875360527532713284b174b154b1ba71b75165b061b0b490b46084303210b753b7327532713280b1b351b251b0519231325021505310) = box23068_6_gram43_run64 :=
  run_from_eq row23068Orientation.signs 32 43 0x42a3a2734253a24343a2a3424231732143214390a3b871945473a27342737453753254b1ba714371b75143514051732143b0b4904390b960b460a3b8b7a842977194a184605284b174b154b1ba71b7514051b490b960b4606510b7a87194a184875360527532713284b174b154b1ba71b75165b061b0b490b46084303210b753b7327532713280b1b351b251b0519231325021505310 box23068_6_gram43_run0_eq (run_from_eq row23068Orientation.signs 32 11 0x42a3a2734253a24343a2a3424231732143214390a3b871945473a27342737453753254b1ba714371b75143514051732143b0b4904390b960b460a3b8b7a842977194a184605284b174b154b1ba71b7514051b490b960 box23068_6_gram43_run32_eq (box23068_6_gram43_run64_eq))

def box23068_6_gram43 : Tree 12 := .close 75 0x42a3a2734253a24343a2a3424231732143214390a3b871945473a27342737453753254b1ba714371b75143514051732143b0b4904390b960b460a3b8b7a842977194a184605284b174b154b1ba71b7514051b490b960b4606510b7a87194a184875360527532713284b174b154b1ba71b75165b061b0b490b46084303210b753b7327532713280b1b351b251b0519231325021505310
private theorem box23068_6_gram43_checked : box23068_6_gram43.checkToFrom row23068Orientation.signs (fun _ => false) box23068_6_gram42_left = true :=
  Tree.checkToFrom_close_eq box23068_6_gram43_run (by decide +kernel)

private def box23068_6_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_6_gram42_right.bind (run row23068Orientation.signs 32 0xa14343a2a342a142a132423143214390a3b8a2734273ba71b751405173214321a3b871945473427374537532ba714371b751435143b032104297b7532153b73275327132b351b251b0519231325021505310))).map Grid.toRows)
private def box23068_6_gram44_run0 : Option (Grid 12) := box23068_6_gram44_run0Rows.map Grid.ofRows
private theorem box23068_6_gram44_run0_eq : (box23068_6_gram42_right.bind (run row23068Orientation.signs 32 0xa14343a2a342a142a132423143214390a3b8a2734273ba71b751405173214321a3b871945473427374537532ba714371b751435143b032104297b7532153b73275327132b351b251b0519231325021505310)) = box23068_6_gram44_run0 := by decide +kernel

private def box23068_6_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_6_gram44_run0.bind (run row23068Orientation.signs 9 0xa14343a2a342a142a132423143214390a3b8))).map Grid.toRows)
private def box23068_6_gram44_run32 : Option (Grid 12) := box23068_6_gram44_run32Rows.map Grid.ofRows
private theorem box23068_6_gram44_run32_eq : (box23068_6_gram44_run0.bind (run row23068Orientation.signs 9 0xa14343a2a342a142a132423143214390a3b8)) = box23068_6_gram44_run32 := by decide +kernel

private theorem box23068_6_gram44_run : box23068_6_gram42_right.bind (run row23068Orientation.signs 41 0xa14343a2a342a142a132423143214390a3b8a2734273ba71b751405173214321a3b871945473427374537532ba714371b751435143b032104297b7532153b73275327132b351b251b0519231325021505310) = box23068_6_gram44_run32 :=
  run_from_eq row23068Orientation.signs 32 9 0xa14343a2a342a142a132423143214390a3b8a2734273ba71b751405173214321a3b871945473427374537532ba714371b751435143b032104297b7532153b73275327132b351b251b0519231325021505310 box23068_6_gram44_run0_eq (box23068_6_gram44_run32_eq)

def box23068_6_gram44 : Tree 12 := .close 41 0xa14343a2a342a142a132423143214390a3b8a2734273ba71b751405173214321a3b871945473427374537532ba714371b751435143b032104297b7532153b73275327132b351b251b0519231325021505310
private theorem box23068_6_gram44_checked : box23068_6_gram44.checkToFrom row23068Orientation.signs (fun _ => false) box23068_6_gram42_right = true :=
  Tree.checkToFrom_close_eq box23068_6_gram44_run (by decide +kernel)

def box23068_6_gram42 : Tree 12 := .split 17 0x71947460763263526510a18454b1b78191b061b0b960b460843061b5875385b1b051 0 5 (195613790192630) box23068_6_gram43 box23068_6_gram44
private theorem box23068_6_gram42_checked : box23068_6_gram42.checkToFrom row23068Orientation.signs (fun _ => false) box23068_6_gram41_left = true :=
  Tree.checkToFrom_split_eq box23068_6_gram42_run box23068_6_gram42_left_eq box23068_6_gram42_right_eq box23068_6_gram43_checked box23068_6_gram44_checked

private def box23068_6_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_6_gram41_right.bind (run row23068Orientation.signs 19 0x719474607632a1846352651085b154b1b78191b061b0b960b46081b561b5875385b1ba81b051))).map Grid.toRows)
private def box23068_6_gram45_run0 : Option (Grid 12) := box23068_6_gram45_run0Rows.map Grid.ofRows
private theorem box23068_6_gram45_run0_eq : (box23068_6_gram41_right.bind (run row23068Orientation.signs 19 0x719474607632a1846352651085b154b1b78191b061b0b960b46081b561b5875385b1ba81b051)) = box23068_6_gram45_run0 := by decide +kernel

private theorem box23068_6_gram45_run : box23068_6_gram41_right.bind (run row23068Orientation.signs 19 0x719474607632a1846352651085b154b1b78191b061b0b960b46081b561b5875385b1ba81b051) = box23068_6_gram45_run0 :=
  box23068_6_gram45_run0_eq

private def box23068_6_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_6_gram45_run0 0 0 0 5 (195613790192630) false).map Grid.toRows)
private def box23068_6_gram45_left : Option (Grid 12) := box23068_6_gram45_leftRows.map Grid.ofRows
private theorem box23068_6_gram45_left_eq : splitChild? row23068Orientation.signs box23068_6_gram45_run0 0 0 0 5 (195613790192630) false = box23068_6_gram45_left := by decide +kernel

private def box23068_6_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_6_gram45_run0 0 0 0 5 (195613790192630) true).map Grid.toRows)
private def box23068_6_gram45_right : Option (Grid 12) := box23068_6_gram45_rightRows.map Grid.ofRows
private theorem box23068_6_gram45_right_eq : splitChild? row23068Orientation.signs box23068_6_gram45_run0 0 0 0 5 (195613790192630) true = box23068_6_gram45_right := by decide +kernel

private def box23068_6_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_6_gram45_left.bind (run row23068Orientation.signs 32 0x71a4a174a17374537532713254b1b471437143517321a3b8719474b154b1ba71b471b75143b0b7a87194a18487537532713274b1ba71b751b46084303210b7a88753605275327132b351b0513250215065105310))).map Grid.toRows)
private def box23068_6_gram46_run0 : Option (Grid 12) := box23068_6_gram46_run0Rows.map Grid.ofRows
private theorem box23068_6_gram46_run0_eq : (box23068_6_gram45_left.bind (run row23068Orientation.signs 32 0x71a4a174a17374537532713254b1b471437143517321a3b8719474b154b1ba71b471b75143b0b7a87194a18487537532713274b1ba71b751b46084303210b7a88753605275327132b351b0513250215065105310)) = box23068_6_gram46_run0 := by decide +kernel

private def box23068_6_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_6_gram46_run0.bind (run row23068Orientation.signs 10 0x71a4a174a17374537532713254b1b47143714351))).map Grid.toRows)
private def box23068_6_gram46_run32 : Option (Grid 12) := box23068_6_gram46_run32Rows.map Grid.ofRows
private theorem box23068_6_gram46_run32_eq : (box23068_6_gram46_run0.bind (run row23068Orientation.signs 10 0x71a4a174a17374537532713254b1b47143714351)) = box23068_6_gram46_run32 := by decide +kernel

private theorem box23068_6_gram46_run : box23068_6_gram45_left.bind (run row23068Orientation.signs 42 0x71a4a174a17374537532713254b1b471437143517321a3b8719474b154b1ba71b471b75143b0b7a87194a18487537532713274b1ba71b751b46084303210b7a88753605275327132b351b0513250215065105310) = box23068_6_gram46_run32 :=
  run_from_eq row23068Orientation.signs 32 10 0x71a4a174a17374537532713254b1b471437143517321a3b8719474b154b1ba71b471b75143b0b7a87194a18487537532713274b1ba71b751b46084303210b7a88753605275327132b351b0513250215065105310 box23068_6_gram46_run0_eq (box23068_6_gram46_run32_eq)

def box23068_6_gram46 : Tree 12 := .close 42 0x71a4a174a17374537532713254b1b471437143517321a3b8719474b154b1ba71b471b75143b0b7a87194a18487537532713274b1ba71b751b46084303210b7a88753605275327132b351b0513250215065105310
private theorem box23068_6_gram46_checked : box23068_6_gram46.checkToFrom row23068Orientation.signs (fun _ => false) box23068_6_gram45_left = true :=
  Tree.checkToFrom_close_eq box23068_6_gram46_run (by decide +kernel)

private def box23068_6_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_6_gram45_right.bind (run row23068Orientation.signs 32 0x7532537132717531732171a881a77194a174875374537532713254b1b4714371b75173213210b7a871948753745321537532713254b1435143b0b490b96032102153b351b051325021505310))).map Grid.toRows)
private def box23068_6_gram47_run0 : Option (Grid 12) := box23068_6_gram47_run0Rows.map Grid.ofRows
private theorem box23068_6_gram47_run0_eq : (box23068_6_gram45_right.bind (run row23068Orientation.signs 32 0x7532537132717531732171a881a77194a174875374537532713254b1b4714371b75173213210b7a871948753745321537532713254b1435143b0b490b96032102153b351b051325021505310)) = box23068_6_gram47_run0 := by decide +kernel

private def box23068_6_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_6_gram47_run0.bind (run row23068Orientation.signs 6 0x7532537132717531732171a8))).map Grid.toRows)
private def box23068_6_gram47_run32 : Option (Grid 12) := box23068_6_gram47_run32Rows.map Grid.ofRows
private theorem box23068_6_gram47_run32_eq : (box23068_6_gram47_run0.bind (run row23068Orientation.signs 6 0x7532537132717531732171a8)) = box23068_6_gram47_run32 := by decide +kernel

private theorem box23068_6_gram47_run : box23068_6_gram45_right.bind (run row23068Orientation.signs 38 0x7532537132717531732171a881a77194a174875374537532713254b1b4714371b75173213210b7a871948753745321537532713254b1435143b0b490b96032102153b351b051325021505310) = box23068_6_gram47_run32 :=
  run_from_eq row23068Orientation.signs 32 6 0x7532537132717531732171a881a77194a174875374537532713254b1b4714371b75173213210b7a871948753745321537532713254b1435143b0b490b96032102153b351b051325021505310 box23068_6_gram47_run0_eq (box23068_6_gram47_run32_eq)

def box23068_6_gram47 : Tree 12 := .close 38 0x7532537132717531732171a881a77194a174875374537532713254b1b4714371b75173213210b7a871948753745321537532713254b1435143b0b490b96032102153b351b051325021505310
private theorem box23068_6_gram47_checked : box23068_6_gram47.checkToFrom row23068Orientation.signs (fun _ => false) box23068_6_gram45_right = true :=
  Tree.checkToFrom_close_eq box23068_6_gram47_run (by decide +kernel)

def box23068_6_gram45 : Tree 12 := .split 19 0x719474607632a1846352651085b154b1b78191b061b0b960b46081b561b5875385b1ba81b051 0 5 (195613790192630) box23068_6_gram46 box23068_6_gram47
private theorem box23068_6_gram45_checked : box23068_6_gram45.checkToFrom row23068Orientation.signs (fun _ => false) box23068_6_gram41_right = true :=
  Tree.checkToFrom_split_eq box23068_6_gram45_run box23068_6_gram45_left_eq box23068_6_gram45_right_eq box23068_6_gram46_checked box23068_6_gram47_checked

def box23068_6_gram41 : Tree 12 := .split 8 0x71327032321021533210215321505310 1 11 (95723369167847) box23068_6_gram42 box23068_6_gram45
private theorem box23068_6_gram41_checked : box23068_6_gram41.checkToFrom row23068Orientation.signs (fun _ => false) box23068_6_gram33_right = true :=
  Tree.checkToFrom_split_eq box23068_6_gram41_run box23068_6_gram41_left_eq box23068_6_gram41_right_eq box23068_6_gram42_checked box23068_6_gram45_checked

def box23068_6_gram33 : Tree 12 := .split 2 0x805185b1 0 5 (184853645898218) box23068_6_gram34 box23068_6_gram41
private theorem box23068_6_gram33_checked : box23068_6_gram33.checkToFrom row23068Orientation.signs (fun _ => false) box23068_6_gram32_left = true :=
  Tree.checkToFrom_split_eq box23068_6_gram33_run box23068_6_gram33_left_eq box23068_6_gram33_right_eq box23068_6_gram34_checked box23068_6_gram41_checked

private def box23068_6_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_6_gram32_right.bind (run row23068Orientation.signs 14 0x85b161b0b18585b1b051b18585b1b18585b1438181b561b5b185ba81))).map Grid.toRows)
private def box23068_6_gram48_run0 : Option (Grid 12) := box23068_6_gram48_run0Rows.map Grid.ofRows
private theorem box23068_6_gram48_run0_eq : (box23068_6_gram32_right.bind (run row23068Orientation.signs 14 0x85b161b0b18585b1b051b18585b1b18585b1438181b561b5b185ba81)) = box23068_6_gram48_run0 := by decide +kernel

private theorem box23068_6_gram48_run : box23068_6_gram32_right.bind (run row23068Orientation.signs 14 0x85b161b0b18585b1b051b18585b1b18585b1438181b561b5b185ba81) = box23068_6_gram48_run0 :=
  box23068_6_gram48_run0_eq

private def box23068_6_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_6_gram48_run0 0 0 0 5 (184853645898218) false).map Grid.toRows)
private def box23068_6_gram48_left : Option (Grid 12) := box23068_6_gram48_leftRows.map Grid.ofRows
private theorem box23068_6_gram48_left_eq : splitChild? row23068Orientation.signs box23068_6_gram48_run0 0 0 0 5 (184853645898218) false = box23068_6_gram48_left := by decide +kernel

private def box23068_6_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_6_gram48_run0 0 0 0 5 (184853645898218) true).map Grid.toRows)
private def box23068_6_gram48_right : Option (Grid 12) := box23068_6_gram48_rightRows.map Grid.ofRows
private theorem box23068_6_gram48_right_eq : splitChild? row23068Orientation.signs box23068_6_gram48_run0 0 0 0 5 (184853645898218) true = box23068_6_gram48_right := by decide +kernel

private def box23068_6_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_6_gram48_left.bind (run row23068Orientation.signs 3 0xb18585315310))).map Grid.toRows)
private def box23068_6_gram49_run0 : Option (Grid 12) := box23068_6_gram49_run0Rows.map Grid.ofRows
private theorem box23068_6_gram49_run0_eq : (box23068_6_gram48_left.bind (run row23068Orientation.signs 3 0xb18585315310)) = box23068_6_gram49_run0 := by decide +kernel

private theorem box23068_6_gram49_run : box23068_6_gram48_left.bind (run row23068Orientation.signs 3 0xb18585315310) = box23068_6_gram49_run0 :=
  box23068_6_gram49_run0_eq

def box23068_6_gram49 : Tree 12 := .close 3 0xb18585315310
private theorem box23068_6_gram49_checked : box23068_6_gram49.checkToFrom row23068Orientation.signs (fun _ => false) box23068_6_gram48_left = true :=
  Tree.checkToFrom_close_eq box23068_6_gram49_run (by decide +kernel)

private def box23068_6_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_6_gram48_right.bind (run row23068Orientation.signs 24 0x32102153753232102153a5813210a184215384513210215354b14061b4603210a3b861b52153b351b051215065105310))).map Grid.toRows)
private def box23068_6_gram50_run0 : Option (Grid 12) := box23068_6_gram50_run0Rows.map Grid.ofRows
private theorem box23068_6_gram50_run0_eq : (box23068_6_gram48_right.bind (run row23068Orientation.signs 24 0x32102153753232102153a5813210a184215384513210215354b14061b4603210a3b861b52153b351b051215065105310)) = box23068_6_gram50_run0 := by decide +kernel

private theorem box23068_6_gram50_run : box23068_6_gram48_right.bind (run row23068Orientation.signs 24 0x32102153753232102153a5813210a184215384513210215354b14061b4603210a3b861b52153b351b051215065105310) = box23068_6_gram50_run0 :=
  box23068_6_gram50_run0_eq

private def box23068_6_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_6_gram50_run0 0 0 1 11 (121164624945140) false).map Grid.toRows)
private def box23068_6_gram50_left : Option (Grid 12) := box23068_6_gram50_leftRows.map Grid.ofRows
private theorem box23068_6_gram50_left_eq : splitChild? row23068Orientation.signs box23068_6_gram50_run0 0 0 1 11 (121164624945140) false = box23068_6_gram50_left := by decide +kernel

private def box23068_6_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_6_gram50_run0 0 0 1 11 (121164624945140) true).map Grid.toRows)
private def box23068_6_gram50_right : Option (Grid 12) := box23068_6_gram50_rightRows.map Grid.ofRows
private theorem box23068_6_gram50_right_eq : splitChild? row23068Orientation.signs box23068_6_gram50_run0 0 0 1 11 (121164624945140) true = box23068_6_gram50_right := by decide +kernel

private def box23068_6_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_6_gram50_left.bind (run row23068Orientation.signs 32 0xb185817585a471a4a184a57354b1b481845154a887a584a5a385a18587a3a573a581a385a184a57354b1a58184618451b490b460a385a184a53286b184b154b1a5814061845161b0b490b960b46061b5a385745385b154b1b051))).map Grid.toRows)
private def box23068_6_gram51_run0 : Option (Grid 12) := box23068_6_gram51_run0Rows.map Grid.ofRows
private theorem box23068_6_gram51_run0_eq : (box23068_6_gram50_left.bind (run row23068Orientation.signs 32 0xb185817585a471a4a184a57354b1b481845154a887a584a5a385a18587a3a573a581a385a184a57354b1a58184618451b490b460a385a184a53286b184b154b1a5814061845161b0b490b960b46061b5a385745385b154b1b051)) = box23068_6_gram51_run0 := by decide +kernel

private def box23068_6_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_6_gram51_run0.bind (run row23068Orientation.signs 13 0xb185817585a471a4a184a57354b1b481845154a887a584a5a385))).map Grid.toRows)
private def box23068_6_gram51_run32 : Option (Grid 12) := box23068_6_gram51_run32Rows.map Grid.ofRows
private theorem box23068_6_gram51_run32_eq : (box23068_6_gram51_run0.bind (run row23068Orientation.signs 13 0xb185817585a471a4a184a57354b1b481845154a887a584a5a385)) = box23068_6_gram51_run32 := by decide +kernel

private theorem box23068_6_gram51_run : box23068_6_gram50_left.bind (run row23068Orientation.signs 45 0xb185817585a471a4a184a57354b1b481845154a887a584a5a385a18587a3a573a581a385a184a57354b1a58184618451b490b460a385a184a53286b184b154b1a5814061845161b0b490b960b46061b5a385745385b154b1b051) = box23068_6_gram51_run32 :=
  run_from_eq row23068Orientation.signs 32 13 0xb185817585a471a4a184a57354b1b481845154a887a584a5a385a18587a3a573a581a385a184a57354b1a58184618451b490b460a385a184a53286b184b154b1a5814061845161b0b490b960b46061b5a385745385b154b1b051 box23068_6_gram51_run0_eq (box23068_6_gram51_run32_eq)

def box23068_6_gram51 : Tree 12 := .close 45 0xb185817585a471a4a184a57354b1b481845154a887a584a5a385a18587a3a573a581a385a184a57354b1a58184618451b490b460a385a184a53286b184b154b1a5814061845161b0b490b960b46061b5a385745385b154b1b051
private theorem box23068_6_gram51_checked : box23068_6_gram51.checkToFrom row23068Orientation.signs (fun _ => false) box23068_6_gram50_left = true :=
  Tree.checkToFrom_close_eq box23068_6_gram51_run (by decide +kernel)

private def box23068_6_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_6_gram50_right.bind (run row23068Orientation.signs 3 0x853181b585b1))).map Grid.toRows)
private def box23068_6_gram52_run0 : Option (Grid 12) := box23068_6_gram52_run0Rows.map Grid.ofRows
private theorem box23068_6_gram52_run0_eq : (box23068_6_gram50_right.bind (run row23068Orientation.signs 3 0x853181b585b1)) = box23068_6_gram52_run0 := by decide +kernel

private theorem box23068_6_gram52_run : box23068_6_gram50_right.bind (run row23068Orientation.signs 3 0x853181b585b1) = box23068_6_gram52_run0 :=
  box23068_6_gram52_run0_eq

def box23068_6_gram52 : Tree 12 := .close 3 0x853181b585b1
private theorem box23068_6_gram52_checked : box23068_6_gram52.checkToFrom row23068Orientation.signs (fun _ => false) box23068_6_gram50_right = true :=
  Tree.checkToFrom_close_eq box23068_6_gram52_run (by decide +kernel)

def box23068_6_gram50 : Tree 12 := .split 24 0x32102153753232102153a5813210a184215384513210215354b14061b4603210a3b861b52153b351b051215065105310 1 11 (121164624945140) box23068_6_gram51 box23068_6_gram52
private theorem box23068_6_gram50_checked : box23068_6_gram50.checkToFrom row23068Orientation.signs (fun _ => false) box23068_6_gram48_right = true :=
  Tree.checkToFrom_split_eq box23068_6_gram50_run box23068_6_gram50_left_eq box23068_6_gram50_right_eq box23068_6_gram51_checked box23068_6_gram52_checked

def box23068_6_gram48 : Tree 12 := .split 14 0x85b161b0b18585b1b051b18585b1b18585b1438181b561b5b185ba81 0 5 (184853645898218) box23068_6_gram49 box23068_6_gram50
private theorem box23068_6_gram48_checked : box23068_6_gram48.checkToFrom row23068Orientation.signs (fun _ => false) box23068_6_gram32_right = true :=
  Tree.checkToFrom_split_eq box23068_6_gram48_run box23068_6_gram48_left_eq box23068_6_gram48_right_eq box23068_6_gram49_checked box23068_6_gram50_checked

def box23068_6_gram32 : Tree 12 := .split 0 0x0 1 11 (110324935870552) box23068_6_gram33 box23068_6_gram48
private theorem box23068_6_gram32_checked : box23068_6_gram32.checkToFrom row23068Orientation.signs (fun _ => false) box23068_6_gram30_right = true :=
  Tree.checkToFrom_split_eq box23068_6_gram32_run box23068_6_gram32_left_eq box23068_6_gram32_right_eq box23068_6_gram33_checked box23068_6_gram48_checked

def box23068_6_gram30 : Tree 12 := .split 9 0x502121303210215332102153ba8121303210 0 5 (163333357309394) box23068_6_gram31 box23068_6_gram32
theorem box23068_6_gram30_checked : box23068_6_gram30.checkToFrom row23068Orientation.signs (fun _ => false) box23068_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box23068_6_gram30_run box23068_6_gram30_left_eq box23068_6_gram30_right_eq box23068_6_gram31_checked box23068_6_gram32_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
