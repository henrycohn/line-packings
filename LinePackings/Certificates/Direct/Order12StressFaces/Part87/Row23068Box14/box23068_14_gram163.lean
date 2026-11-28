module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box14.Bounds

/-! # Gram checks for row 23068 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23068_14_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_14_gram145_right.bind (run row23068Orientation.signs 3 0x438181b5ba81))).map Grid.toRows)
private def box23068_14_gram163_run0 : Option (Grid 12) := box23068_14_gram163_run0Rows.map Grid.ofRows
private theorem box23068_14_gram163_run0_eq : (box23068_14_gram145_right.bind (run row23068Orientation.signs 3 0x438181b5ba81)) = box23068_14_gram163_run0 := by decide +kernel

private theorem box23068_14_gram163_run : box23068_14_gram145_right.bind (run row23068Orientation.signs 3 0x438181b5ba81) = box23068_14_gram163_run0 :=
  box23068_14_gram163_run0_eq

private def box23068_14_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_14_gram163_run0 0 0 0 5 (198587637356329) false).map Grid.toRows)
private def box23068_14_gram163_left : Option (Grid 12) := box23068_14_gram163_leftRows.map Grid.ofRows
private theorem box23068_14_gram163_left_eq : splitChild? row23068Orientation.signs box23068_14_gram163_run0 0 0 0 5 (198587637356329) false = box23068_14_gram163_left := by decide +kernel

private def box23068_14_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_14_gram163_run0 0 0 0 5 (198587637356329) true).map Grid.toRows)
private def box23068_14_gram163_right : Option (Grid 12) := box23068_14_gram163_rightRows.map Grid.ofRows
private theorem box23068_14_gram163_right_eq : splitChild? row23068Orientation.signs box23068_14_gram163_run0 0 0 0 5 (198587637356329) true = box23068_14_gram163_right := by decide +kernel

private def box23068_14_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_14_gram163_left.bind (run row23068Orientation.signs 10 0x74606052753271327032321065b2b25121505310))).map Grid.toRows)
private def box23068_14_gram164_run0 : Option (Grid 12) := box23068_14_gram164_run0Rows.map Grid.ofRows
private theorem box23068_14_gram164_run0_eq : (box23068_14_gram163_left.bind (run row23068Orientation.signs 10 0x74606052753271327032321065b2b25121505310)) = box23068_14_gram164_run0 := by decide +kernel

private theorem box23068_14_gram164_run : box23068_14_gram163_left.bind (run row23068Orientation.signs 10 0x74606052753271327032321065b2b25121505310) = box23068_14_gram164_run0 :=
  box23068_14_gram164_run0_eq

private def box23068_14_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_14_gram164_run0 0 0 1 11 (104427669013725) false).map Grid.toRows)
private def box23068_14_gram164_left : Option (Grid 12) := box23068_14_gram164_leftRows.map Grid.ofRows
private theorem box23068_14_gram164_left_eq : splitChild? row23068Orientation.signs box23068_14_gram164_run0 0 0 1 11 (104427669013725) false = box23068_14_gram164_left := by decide +kernel

private def box23068_14_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_14_gram164_run0 0 0 1 11 (104427669013725) true).map Grid.toRows)
private def box23068_14_gram164_right : Option (Grid 12) := box23068_14_gram164_rightRows.map Grid.ofRows
private theorem box23068_14_gram164_right_eq : splitChild? row23068Orientation.signs box23068_14_gram164_run0 0 0 1 11 (104427669013725) true = box23068_14_gram164_right := by decide +kernel

private def box23068_14_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_14_gram164_left.bind (run row23068Orientation.signs 14 0x429754b1b460a18440618451923191b061b0b96061b585b154b1b051))).map Grid.toRows)
private def box23068_14_gram165_run0 : Option (Grid 12) := box23068_14_gram165_run0Rows.map Grid.ofRows
private theorem box23068_14_gram165_run0_eq : (box23068_14_gram164_left.bind (run row23068Orientation.signs 14 0x429754b1b460a18440618451923191b061b0b96061b585b154b1b051)) = box23068_14_gram165_run0 := by decide +kernel

private theorem box23068_14_gram165_run : box23068_14_gram164_left.bind (run row23068Orientation.signs 14 0x429754b1b460a18440618451923191b061b0b96061b585b154b1b051) = box23068_14_gram165_run0 :=
  box23068_14_gram165_run0_eq

private def box23068_14_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_14_gram165_run0 0 0 0 5 (193216745163240) false).map Grid.toRows)
private def box23068_14_gram165_left : Option (Grid 12) := box23068_14_gram165_leftRows.map Grid.ofRows
private theorem box23068_14_gram165_left_eq : splitChild? row23068Orientation.signs box23068_14_gram165_run0 0 0 0 5 (193216745163240) false = box23068_14_gram165_left := by decide +kernel

private def box23068_14_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_14_gram165_run0 0 0 0 5 (193216745163240) true).map Grid.toRows)
private def box23068_14_gram165_right : Option (Grid 12) := box23068_14_gram165_rightRows.map Grid.ofRows
private theorem box23068_14_gram165_right_eq : splitChild? row23068Orientation.signs box23068_14_gram165_run0 0 0 0 5 (193216745163240) true = box23068_14_gram165_right := by decide +kernel

private def box23068_14_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_14_gram165_left.bind (run row23068Orientation.signs 32 0xb18585a4a57354737453a34275328432542173214321a3b87194a273427374537532543254b142b1ba71b751435173214321b460a3b84297a1b4719474b154b1ba71b471b7514051b74154319231b4214321b460429771949174745382536052b7327532713254b140619231432191b061b0b490b960b460321042977194745365b260527532b3514351b251b0519231325021505310))).map Grid.toRows)
private def box23068_14_gram166_run0 : Option (Grid 12) := box23068_14_gram166_run0Rows.map Grid.ofRows
private theorem box23068_14_gram166_run0_eq : (box23068_14_gram165_left.bind (run row23068Orientation.signs 32 0xb18585a4a57354737453a34275328432542173214321a3b87194a273427374537532543254b142b1ba71b751435173214321b460a3b84297a1b4719474b154b1ba71b471b7514051b74154319231b4214321b460429771949174745382536052b7327532713254b140619231432191b061b0b490b960b460321042977194745365b260527532b3514351b251b0519231325021505310)) = box23068_14_gram166_run0 := by decide +kernel

private def box23068_14_gram166_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_14_gram166_run0.bind (run row23068Orientation.signs 32 0xb18585a4a57354737453a34275328432542173214321a3b87194a273427374537532543254b142b1ba71b751435173214321b460a3b84297a1b4719474b154b1ba71b471b7514051b74154319231b4214321b4604297))).map Grid.toRows)
private def box23068_14_gram166_run32 : Option (Grid 12) := box23068_14_gram166_run32Rows.map Grid.ofRows
private theorem box23068_14_gram166_run32_eq : (box23068_14_gram166_run0.bind (run row23068Orientation.signs 32 0xb18585a4a57354737453a34275328432542173214321a3b87194a273427374537532543254b142b1ba71b751435173214321b460a3b84297a1b4719474b154b1ba71b471b7514051b74154319231b4214321b4604297)) = box23068_14_gram166_run32 := by decide +kernel

private def box23068_14_gram166_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_14_gram166_run32.bind (run row23068Orientation.signs 11 0xb18585a4a57354737453a34275328432542173214321))).map Grid.toRows)
private def box23068_14_gram166_run64 : Option (Grid 12) := box23068_14_gram166_run64Rows.map Grid.ofRows
private theorem box23068_14_gram166_run64_eq : (box23068_14_gram166_run32.bind (run row23068Orientation.signs 11 0xb18585a4a57354737453a34275328432542173214321)) = box23068_14_gram166_run64 := by decide +kernel

private theorem box23068_14_gram166_run : box23068_14_gram165_left.bind (run row23068Orientation.signs 75 0xb18585a4a57354737453a34275328432542173214321a3b87194a273427374537532543254b142b1ba71b751435173214321b460a3b84297a1b4719474b154b1ba71b471b7514051b74154319231b4214321b460429771949174745382536052b7327532713254b140619231432191b061b0b490b960b460321042977194745365b260527532b3514351b251b0519231325021505310) = box23068_14_gram166_run64 :=
  run_from_eq row23068Orientation.signs 32 43 0xb18585a4a57354737453a34275328432542173214321a3b87194a273427374537532543254b142b1ba71b751435173214321b460a3b84297a1b4719474b154b1ba71b471b7514051b74154319231b4214321b460429771949174745382536052b7327532713254b140619231432191b061b0b490b960b460321042977194745365b260527532b3514351b251b0519231325021505310 box23068_14_gram166_run0_eq (run_from_eq row23068Orientation.signs 32 11 0xb18585a4a57354737453a34275328432542173214321a3b87194a273427374537532543254b142b1ba71b751435173214321b460a3b84297a1b4719474b154b1ba71b471b7514051b74154319231b4214321b4604297 box23068_14_gram166_run32_eq (box23068_14_gram166_run64_eq))

def box23068_14_gram166 : Tree 12 := .close 75 0xb18585a4a57354737453a34275328432542173214321a3b87194a273427374537532543254b142b1ba71b751435173214321b460a3b84297a1b4719474b154b1ba71b471b7514051b74154319231b4214321b460429771949174745382536052b7327532713254b140619231432191b061b0b490b960b460321042977194745365b260527532b3514351b251b0519231325021505310
private theorem box23068_14_gram166_checked : box23068_14_gram166.checkToFrom row23068Orientation.signs (fun _ => false) box23068_14_gram165_left = true :=
  Tree.checkToFrom_close_eq box23068_14_gram166_run (by decide +kernel)

private def box23068_14_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_14_gram165_right.bind (run row23068Orientation.signs 32 0x82a442a3a283a273425384a2a342843254b1a2815471a27173214321b460a3b87194a174a273427374537532713254b1ba71b7514051b741b421542173214321b460a3b842977194547374538253753254327132405154319231432191b0b960321042977453b732753242b1b3514351b251b0519231325021505310))).map Grid.toRows)
private def box23068_14_gram167_run0 : Option (Grid 12) := box23068_14_gram167_run0Rows.map Grid.ofRows
private theorem box23068_14_gram167_run0_eq : (box23068_14_gram165_right.bind (run row23068Orientation.signs 32 0x82a442a3a283a273425384a2a342843254b1a2815471a27173214321b460a3b87194a174a273427374537532713254b1ba71b7514051b741b421542173214321b460a3b842977194547374538253753254327132405154319231432191b0b960321042977453b732753242b1b3514351b251b0519231325021505310)) = box23068_14_gram167_run0 := by decide +kernel

private def box23068_14_gram167_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_14_gram167_run0.bind (run row23068Orientation.signs 30 0x82a442a3a283a273425384a2a342843254b1a2815471a27173214321b460a3b87194a174a273427374537532713254b1ba71b7514051b741b4215421))).map Grid.toRows)
private def box23068_14_gram167_run32 : Option (Grid 12) := box23068_14_gram167_run32Rows.map Grid.ofRows
private theorem box23068_14_gram167_run32_eq : (box23068_14_gram167_run0.bind (run row23068Orientation.signs 30 0x82a442a3a283a273425384a2a342843254b1a2815471a27173214321b460a3b87194a174a273427374537532713254b1ba71b7514051b741b4215421)) = box23068_14_gram167_run32 := by decide +kernel

private theorem box23068_14_gram167_run : box23068_14_gram165_right.bind (run row23068Orientation.signs 62 0x82a442a3a283a273425384a2a342843254b1a2815471a27173214321b460a3b87194a174a273427374537532713254b1ba71b7514051b741b421542173214321b460a3b842977194547374538253753254327132405154319231432191b0b960321042977453b732753242b1b3514351b251b0519231325021505310) = box23068_14_gram167_run32 :=
  run_from_eq row23068Orientation.signs 32 30 0x82a442a3a283a273425384a2a342843254b1a2815471a27173214321b460a3b87194a174a273427374537532713254b1ba71b7514051b741b421542173214321b460a3b842977194547374538253753254327132405154319231432191b0b960321042977453b732753242b1b3514351b251b0519231325021505310 box23068_14_gram167_run0_eq (box23068_14_gram167_run32_eq)

def box23068_14_gram167 : Tree 12 := .close 62 0x82a442a3a283a273425384a2a342843254b1a2815471a27173214321b460a3b87194a174a273427374537532713254b1ba71b7514051b741b421542173214321b460a3b842977194547374538253753254327132405154319231432191b0b960321042977453b732753242b1b3514351b251b0519231325021505310
private theorem box23068_14_gram167_checked : box23068_14_gram167.checkToFrom row23068Orientation.signs (fun _ => false) box23068_14_gram165_right = true :=
  Tree.checkToFrom_close_eq box23068_14_gram167_run (by decide +kernel)

def box23068_14_gram165 : Tree 12 := .split 14 0x429754b1b460a18440618451923191b061b0b96061b585b154b1b051 0 5 (193216745163240) box23068_14_gram166 box23068_14_gram167
private theorem box23068_14_gram165_checked : box23068_14_gram165.checkToFrom row23068Orientation.signs (fun _ => false) box23068_14_gram164_left = true :=
  Tree.checkToFrom_split_eq box23068_14_gram165_run box23068_14_gram165_left_eq box23068_14_gram165_right_eq box23068_14_gram166_checked box23068_14_gram167_checked

private def box23068_14_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_14_gram164_right.bind (run row23068Orientation.signs 32 0x709474b1b781b751719474b1b781b751719474b1b781b751719474b1719474b1b751719474b1719474b1719474b1b78154b1b4607194b753875385b165b1406191b061b0b960b31081b561b5b051))).map Grid.toRows)
private def box23068_14_gram168_run0 : Option (Grid 12) := box23068_14_gram168_run0Rows.map Grid.ofRows
private theorem box23068_14_gram168_run0_eq : (box23068_14_gram164_right.bind (run row23068Orientation.signs 32 0x709474b1b781b751719474b1b781b751719474b1b781b751719474b1719474b1b751719474b1719474b1719474b1b78154b1b4607194b753875385b165b1406191b061b0b960b31081b561b5b051)) = box23068_14_gram168_run0 := by decide +kernel

private def box23068_14_gram168_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_14_gram168_run0.bind (run row23068Orientation.signs 7 0x709474b1b781b751719474b1b781))).map Grid.toRows)
private def box23068_14_gram168_run32 : Option (Grid 12) := box23068_14_gram168_run32Rows.map Grid.ofRows
private theorem box23068_14_gram168_run32_eq : (box23068_14_gram168_run0.bind (run row23068Orientation.signs 7 0x709474b1b781b751719474b1b781)) = box23068_14_gram168_run32 := by decide +kernel

private theorem box23068_14_gram168_run : box23068_14_gram164_right.bind (run row23068Orientation.signs 39 0x709474b1b781b751719474b1b781b751719474b1b781b751719474b1719474b1b751719474b1719474b1719474b1b78154b1b4607194b753875385b165b1406191b061b0b960b31081b561b5b051) = box23068_14_gram168_run32 :=
  run_from_eq row23068Orientation.signs 32 7 0x709474b1b781b751719474b1b781b751719474b1b781b751719474b1719474b1b751719474b1719474b1719474b1b78154b1b4607194b753875385b165b1406191b061b0b960b31081b561b5b051 box23068_14_gram168_run0_eq (box23068_14_gram168_run32_eq)

private def box23068_14_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_14_gram168_run32 0 0 0 5 (193216745163240) false).map Grid.toRows)
private def box23068_14_gram168_left : Option (Grid 12) := box23068_14_gram168_leftRows.map Grid.ofRows
private theorem box23068_14_gram168_left_eq : splitChild? row23068Orientation.signs box23068_14_gram168_run32 0 0 0 5 (193216745163240) false = box23068_14_gram168_left := by decide +kernel

private def box23068_14_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_14_gram168_run32 0 0 0 5 (193216745163240) true).map Grid.toRows)
private def box23068_14_gram168_right : Option (Grid 12) := box23068_14_gram168_rightRows.map Grid.ofRows
private theorem box23068_14_gram168_right_eq : splitChild? row23068Orientation.signs box23068_14_gram168_run32 0 0 0 5 (193216745163240) true = box23068_14_gram168_right := by decide +kernel

private def box23068_14_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_14_gram168_left.bind (run row23068Orientation.signs 32 0x74324371327173414231732171a84375a1747354547342738753745375325432713254b142b173214321b460429743757194a184547374536052753254b140619231432191b061b0b960b4603210429765b260524351b251b05192317450325021505310))).map Grid.toRows)
private def box23068_14_gram169_run0 : Option (Grid 12) := box23068_14_gram169_run0Rows.map Grid.ofRows
private theorem box23068_14_gram169_run0_eq : (box23068_14_gram168_left.bind (run row23068Orientation.signs 32 0x74324371327173414231732171a84375a1747354547342738753745375325432713254b142b173214321b460429743757194a184547374536052753254b140619231432191b061b0b960b4603210429765b260524351b251b05192317450325021505310)) = box23068_14_gram169_run0 := by decide +kernel

private def box23068_14_gram169_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_14_gram169_run0.bind (run row23068Orientation.signs 18 0x74324371327173414231732171a84375a1747354547342738753745375325432713254b1))).map Grid.toRows)
private def box23068_14_gram169_run32 : Option (Grid 12) := box23068_14_gram169_run32Rows.map Grid.ofRows
private theorem box23068_14_gram169_run32_eq : (box23068_14_gram169_run0.bind (run row23068Orientation.signs 18 0x74324371327173414231732171a84375a1747354547342738753745375325432713254b1)) = box23068_14_gram169_run32 := by decide +kernel

private theorem box23068_14_gram169_run : box23068_14_gram168_left.bind (run row23068Orientation.signs 50 0x74324371327173414231732171a84375a1747354547342738753745375325432713254b142b173214321b460429743757194a184547374536052753254b140619231432191b061b0b960b4603210429765b260524351b251b05192317450325021505310) = box23068_14_gram169_run32 :=
  run_from_eq row23068Orientation.signs 32 18 0x74324371327173414231732171a84375a1747354547342738753745375325432713254b142b173214321b460429743757194a184547374536052753254b140619231432191b061b0b960b4603210429765b260524351b251b05192317450325021505310 box23068_14_gram169_run0_eq (box23068_14_gram169_run32_eq)

def box23068_14_gram169 : Tree 12 := .close 50 0x74324371327173414231732171a84375a1747354547342738753745375325432713254b142b173214321b460429743757194a184547374536052753254b140619231432191b061b0b960b4603210429765b260524351b251b05192317450325021505310
private theorem box23068_14_gram169_checked : box23068_14_gram169.checkToFrom row23068Orientation.signs (fun _ => false) box23068_14_gram168_left = true :=
  Tree.checkToFrom_close_eq box23068_14_gram169_run (by decide +kernel)

private def box23068_14_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_14_gram168_right.bind (run row23068Orientation.signs 30 0x71a8a174a154a57354738753745375325432713273214321a3b8429771947453753254329231432191b0b960321042974351b0519231325021505310))).map Grid.toRows)
private def box23068_14_gram170_run0 : Option (Grid 12) := box23068_14_gram170_run0Rows.map Grid.ofRows
private theorem box23068_14_gram170_run0_eq : (box23068_14_gram168_right.bind (run row23068Orientation.signs 30 0x71a8a174a154a57354738753745375325432713273214321a3b8429771947453753254329231432191b0b960321042974351b0519231325021505310)) = box23068_14_gram170_run0 := by decide +kernel

private theorem box23068_14_gram170_run : box23068_14_gram168_right.bind (run row23068Orientation.signs 30 0x71a8a174a154a57354738753745375325432713273214321a3b8429771947453753254329231432191b0b960321042974351b0519231325021505310) = box23068_14_gram170_run0 :=
  box23068_14_gram170_run0_eq

def box23068_14_gram170 : Tree 12 := .close 30 0x71a8a174a154a57354738753745375325432713273214321a3b8429771947453753254329231432191b0b960321042974351b0519231325021505310
private theorem box23068_14_gram170_checked : box23068_14_gram170.checkToFrom row23068Orientation.signs (fun _ => false) box23068_14_gram168_right = true :=
  Tree.checkToFrom_close_eq box23068_14_gram170_run (by decide +kernel)

def box23068_14_gram168 : Tree 12 := .split 39 0x709474b1b781b751719474b1b781b751719474b1b781b751719474b1719474b1b751719474b1719474b1719474b1b78154b1b4607194b753875385b165b1406191b061b0b960b31081b561b5b051 0 5 (193216745163240) box23068_14_gram169 box23068_14_gram170
private theorem box23068_14_gram168_checked : box23068_14_gram168.checkToFrom row23068Orientation.signs (fun _ => false) box23068_14_gram164_right = true :=
  Tree.checkToFrom_split_eq box23068_14_gram168_run box23068_14_gram168_left_eq box23068_14_gram168_right_eq box23068_14_gram169_checked box23068_14_gram170_checked

def box23068_14_gram164 : Tree 12 := .split 10 0x74606052753271327032321065b2b25121505310 1 11 (104427669013725) box23068_14_gram165 box23068_14_gram168
private theorem box23068_14_gram164_checked : box23068_14_gram164.checkToFrom row23068Orientation.signs (fun _ => false) box23068_14_gram163_left = true :=
  Tree.checkToFrom_split_eq box23068_14_gram164_run box23068_14_gram164_left_eq box23068_14_gram164_right_eq box23068_14_gram165_checked box23068_14_gram168_checked

private def box23068_14_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_14_gram163_right.bind (run row23068Orientation.signs 14 0x7532713265103210215361b0b460321061b52153b051325021505310))).map Grid.toRows)
private def box23068_14_gram171_run0 : Option (Grid 12) := box23068_14_gram171_run0Rows.map Grid.ofRows
private theorem box23068_14_gram171_run0_eq : (box23068_14_gram163_right.bind (run row23068Orientation.signs 14 0x7532713265103210215361b0b460321061b52153b051325021505310)) = box23068_14_gram171_run0 := by decide +kernel

private theorem box23068_14_gram171_run : box23068_14_gram163_right.bind (run row23068Orientation.signs 14 0x7532713265103210215361b0b460321061b52153b051325021505310) = box23068_14_gram171_run0 :=
  box23068_14_gram171_run0_eq

private def box23068_14_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_14_gram171_run0 0 0 1 11 (104427669013725) false).map Grid.toRows)
private def box23068_14_gram171_left : Option (Grid 12) := box23068_14_gram171_leftRows.map Grid.ofRows
private theorem box23068_14_gram171_left_eq : splitChild? row23068Orientation.signs box23068_14_gram171_run0 0 0 1 11 (104427669013725) false = box23068_14_gram171_left := by decide +kernel

private def box23068_14_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_14_gram171_run0 0 0 1 11 (104427669013725) true).map Grid.toRows)
private def box23068_14_gram171_right : Option (Grid 12) := box23068_14_gram171_rightRows.map Grid.ofRows
private theorem box23068_14_gram171_right_eq : splitChild? row23068Orientation.signs box23068_14_gram171_run0 0 0 1 11 (104427669013725) true = box23068_14_gram171_right := by decide +kernel

private def box23068_14_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_14_gram171_left.bind (run row23068Orientation.signs 14 0x54b1b460a18465b140b1845191b061b0b960b46085b154b140b1b051))).map Grid.toRows)
private def box23068_14_gram172_run0 : Option (Grid 12) := box23068_14_gram172_run0Rows.map Grid.ofRows
private theorem box23068_14_gram172_run0_eq : (box23068_14_gram171_left.bind (run row23068Orientation.signs 14 0x54b1b460a18465b140b1845191b061b0b960b46085b154b140b1b051)) = box23068_14_gram172_run0 := by decide +kernel

private theorem box23068_14_gram172_run : box23068_14_gram171_left.bind (run row23068Orientation.signs 14 0x54b1b460a18465b140b1845191b061b0b960b46085b154b140b1b051) = box23068_14_gram172_run0 :=
  box23068_14_gram172_run0_eq

private def box23068_14_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_14_gram172_run0 0 0 0 5 (203958529549417) false).map Grid.toRows)
private def box23068_14_gram172_left : Option (Grid 12) := box23068_14_gram172_leftRows.map Grid.ofRows
private theorem box23068_14_gram172_left_eq : splitChild? row23068Orientation.signs box23068_14_gram172_run0 0 0 0 5 (203958529549417) false = box23068_14_gram172_left := by decide +kernel

private def box23068_14_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_14_gram172_run0 0 0 0 5 (203958529549417) true).map Grid.toRows)
private def box23068_14_gram172_right : Option (Grid 12) := box23068_14_gram172_rightRows.map Grid.ofRows
private theorem box23068_14_gram172_right_eq : splitChild? row23068Orientation.signs box23068_14_gram172_run0 0 0 0 5 (203958529549417) true = box23068_14_gram172_right := by decide +kernel

private def box23068_14_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_14_gram172_left.bind (run row23068Orientation.signs 32 0xa14343a2a382a342a13282a1a281a271327142514321a3b87194a1745473a27342737453753254327132ba71b7514351b74173214321a3b87194a17442737453825375325432713254b142b173214321b46032104297719474536052b732753240b1b3514351b251b0519231325021505310))).map Grid.toRows)
private def box23068_14_gram173_run0 : Option (Grid 12) := box23068_14_gram173_run0Rows.map Grid.ofRows
private theorem box23068_14_gram173_run0_eq : (box23068_14_gram172_left.bind (run row23068Orientation.signs 32 0xa14343a2a382a342a13282a1a281a271327142514321a3b87194a1745473a27342737453753254327132ba71b7514351b74173214321a3b87194a17442737453825375325432713254b142b173214321b46032104297719474536052b732753240b1b3514351b251b0519231325021505310)) = box23068_14_gram173_run0 := by decide +kernel

private def box23068_14_gram173_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_14_gram173_run0.bind (run row23068Orientation.signs 25 0xa14343a2a382a342a13282a1a281a271327142514321a3b87194a1745473a27342737453753254327132ba71b7514351b741))).map Grid.toRows)
private def box23068_14_gram173_run32 : Option (Grid 12) := box23068_14_gram173_run32Rows.map Grid.ofRows
private theorem box23068_14_gram173_run32_eq : (box23068_14_gram173_run0.bind (run row23068Orientation.signs 25 0xa14343a2a382a342a13282a1a281a271327142514321a3b87194a1745473a27342737453753254327132ba71b7514351b741)) = box23068_14_gram173_run32 := by decide +kernel

private theorem box23068_14_gram173_run : box23068_14_gram172_left.bind (run row23068Orientation.signs 57 0xa14343a2a382a342a13282a1a281a271327142514321a3b87194a1745473a27342737453753254327132ba71b7514351b74173214321a3b87194a17442737453825375325432713254b142b173214321b46032104297719474536052b732753240b1b3514351b251b0519231325021505310) = box23068_14_gram173_run32 :=
  run_from_eq row23068Orientation.signs 32 25 0xa14343a2a382a342a13282a1a281a271327142514321a3b87194a1745473a27342737453753254327132ba71b7514351b74173214321a3b87194a17442737453825375325432713254b142b173214321b46032104297719474536052b732753240b1b3514351b251b0519231325021505310 box23068_14_gram173_run0_eq (box23068_14_gram173_run32_eq)

def box23068_14_gram173 : Tree 12 := .close 57 0xa14343a2a382a342a13282a1a281a271327142514321a3b87194a1745473a27342737453753254327132ba71b7514351b74173214321a3b87194a17442737453825375325432713254b142b173214321b46032104297719474536052b732753240b1b3514351b251b0519231325021505310
private theorem box23068_14_gram173_checked : box23068_14_gram173.checkToFrom row23068Orientation.signs (fun _ => false) box23068_14_gram172_left = true :=
  Tree.checkToFrom_close_eq box23068_14_gram173_run (by decide +kernel)

private def box23068_14_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_14_gram172_right.bind (run row23068Orientation.signs 32 0xa753a54343a2a382a3427532a5b154b182a1ba81a581a281ba715471a2713271b751425173214321b4607194a1745473a273427374538253753254327132732143213210a3b8429771947453753240b1b3514351b0519231325021505310))).map Grid.toRows)
private def box23068_14_gram174_run0 : Option (Grid 12) := box23068_14_gram174_run0Rows.map Grid.ofRows
private theorem box23068_14_gram174_run0_eq : (box23068_14_gram172_right.bind (run row23068Orientation.signs 32 0xa753a54343a2a382a3427532a5b154b182a1ba81a581a281ba715471a2713271b751425173214321b4607194a1745473a273427374538253753254327132732143213210a3b8429771947453753240b1b3514351b0519231325021505310)) = box23068_14_gram174_run0 := by decide +kernel

private def box23068_14_gram174_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_14_gram174_run0.bind (run row23068Orientation.signs 15 0xa753a54343a2a382a3427532a5b154b182a1ba81a581a281ba715471a271))).map Grid.toRows)
private def box23068_14_gram174_run32 : Option (Grid 12) := box23068_14_gram174_run32Rows.map Grid.ofRows
private theorem box23068_14_gram174_run32_eq : (box23068_14_gram174_run0.bind (run row23068Orientation.signs 15 0xa753a54343a2a382a3427532a5b154b182a1ba81a581a281ba715471a271)) = box23068_14_gram174_run32 := by decide +kernel

private theorem box23068_14_gram174_run : box23068_14_gram172_right.bind (run row23068Orientation.signs 47 0xa753a54343a2a382a3427532a5b154b182a1ba81a581a281ba715471a2713271b751425173214321b4607194a1745473a273427374538253753254327132732143213210a3b8429771947453753240b1b3514351b0519231325021505310) = box23068_14_gram174_run32 :=
  run_from_eq row23068Orientation.signs 32 15 0xa753a54343a2a382a3427532a5b154b182a1ba81a581a281ba715471a2713271b751425173214321b4607194a1745473a273427374538253753254327132732143213210a3b8429771947453753240b1b3514351b0519231325021505310 box23068_14_gram174_run0_eq (box23068_14_gram174_run32_eq)

def box23068_14_gram174 : Tree 12 := .close 47 0xa753a54343a2a382a3427532a5b154b182a1ba81a581a281ba715471a2713271b751425173214321b4607194a1745473a273427374538253753254327132732143213210a3b8429771947453753240b1b3514351b0519231325021505310
private theorem box23068_14_gram174_checked : box23068_14_gram174.checkToFrom row23068Orientation.signs (fun _ => false) box23068_14_gram172_right = true :=
  Tree.checkToFrom_close_eq box23068_14_gram174_run (by decide +kernel)

def box23068_14_gram172 : Tree 12 := .split 14 0x54b1b460a18465b140b1845191b061b0b960b46085b154b140b1b051 0 5 (203958529549417) box23068_14_gram173 box23068_14_gram174
private theorem box23068_14_gram172_checked : box23068_14_gram172.checkToFrom row23068Orientation.signs (fun _ => false) box23068_14_gram171_left = true :=
  Tree.checkToFrom_split_eq box23068_14_gram172_run box23068_14_gram172_left_eq box23068_14_gram172_right_eq box23068_14_gram173_checked box23068_14_gram174_checked

private def box23068_14_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_14_gram171_right.bind (run row23068Orientation.signs 32 0x719474b1b781b751719474b1b781b751719474b1b781b751719474b154b1b781b751b460719474b140b1b781b751b460719474b140b1b460719474b1b75140b1b7817194875385b191b0b96081b5b753745354b1b051b310))).map Grid.toRows)
private def box23068_14_gram175_run0 : Option (Grid 12) := box23068_14_gram175_run0Rows.map Grid.ofRows
private theorem box23068_14_gram175_run0_eq : (box23068_14_gram171_right.bind (run row23068Orientation.signs 32 0x719474b1b781b751719474b1b781b751719474b1b781b751719474b154b1b781b751b460719474b140b1b781b751b460719474b140b1b460719474b1b75140b1b7817194875385b191b0b96081b5b753745354b1b051b310)) = box23068_14_gram175_run0 := by decide +kernel

private def box23068_14_gram175_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_14_gram175_run0.bind (run row23068Orientation.signs 12 0x719474b1b781b751719474b1b781b751719474b1b781b751))).map Grid.toRows)
private def box23068_14_gram175_run32 : Option (Grid 12) := box23068_14_gram175_run32Rows.map Grid.ofRows
private theorem box23068_14_gram175_run32_eq : (box23068_14_gram175_run0.bind (run row23068Orientation.signs 12 0x719474b1b781b751719474b1b781b751719474b1b781b751)) = box23068_14_gram175_run32 := by decide +kernel

private theorem box23068_14_gram175_run : box23068_14_gram171_right.bind (run row23068Orientation.signs 44 0x719474b1b781b751719474b1b781b751719474b1b781b751719474b154b1b781b751b460719474b140b1b781b751b460719474b140b1b460719474b1b75140b1b7817194875385b191b0b96081b5b753745354b1b051b310) = box23068_14_gram175_run32 :=
  run_from_eq row23068Orientation.signs 32 12 0x719474b1b781b751719474b1b781b751719474b1b781b751719474b154b1b781b751b460719474b140b1b781b751b460719474b140b1b460719474b1b75140b1b7817194875385b191b0b96081b5b753745354b1b051b310 box23068_14_gram175_run0_eq (box23068_14_gram175_run32_eq)

private def box23068_14_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_14_gram175_run32 0 0 0 5 (203958529549417) false).map Grid.toRows)
private def box23068_14_gram175_left : Option (Grid 12) := box23068_14_gram175_leftRows.map Grid.ofRows
private theorem box23068_14_gram175_left_eq : splitChild? row23068Orientation.signs box23068_14_gram175_run32 0 0 0 5 (203958529549417) false = box23068_14_gram175_left := by decide +kernel

private def box23068_14_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_14_gram175_run32 0 0 0 5 (203958529549417) true).map Grid.toRows)
private def box23068_14_gram175_right : Option (Grid 12) := box23068_14_gram175_rightRows.map Grid.ofRows
private theorem box23068_14_gram175_right_eq : splitChild? row23068Orientation.signs box23068_14_gram175_run32 0 0 0 5 (203958529549417) true = box23068_14_gram175_right := by decide +kernel

private def box23068_14_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_14_gram175_left.bind (run row23068Orientation.signs 32 0x5374735454737453753254b173214321b4607194427374536052753254b14051543173214321b460321042977194745365b275324351b251b0519231325021505310))).map Grid.toRows)
private def box23068_14_gram176_run0 : Option (Grid 12) := box23068_14_gram176_run0Rows.map Grid.ofRows
private theorem box23068_14_gram176_run0_eq : (box23068_14_gram175_left.bind (run row23068Orientation.signs 32 0x5374735454737453753254b173214321b4607194427374536052753254b14051543173214321b460321042977194745365b275324351b251b0519231325021505310)) = box23068_14_gram176_run0 := by decide +kernel

private def box23068_14_gram176_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_14_gram176_run0.bind (run row23068Orientation.signs 1 0x5374))).map Grid.toRows)
private def box23068_14_gram176_run32 : Option (Grid 12) := box23068_14_gram176_run32Rows.map Grid.ofRows
private theorem box23068_14_gram176_run32_eq : (box23068_14_gram176_run0.bind (run row23068Orientation.signs 1 0x5374)) = box23068_14_gram176_run32 := by decide +kernel

private theorem box23068_14_gram176_run : box23068_14_gram175_left.bind (run row23068Orientation.signs 33 0x5374735454737453753254b173214321b4607194427374536052753254b14051543173214321b460321042977194745365b275324351b251b0519231325021505310) = box23068_14_gram176_run32 :=
  run_from_eq row23068Orientation.signs 32 1 0x5374735454737453753254b173214321b4607194427374536052753254b14051543173214321b460321042977194745365b275324351b251b0519231325021505310 box23068_14_gram176_run0_eq (box23068_14_gram176_run32_eq)

def box23068_14_gram176 : Tree 12 := .close 33 0x5374735454737453753254b173214321b4607194427374536052753254b14051543173214321b460321042977194745365b275324351b251b0519231325021505310
private theorem box23068_14_gram176_checked : box23068_14_gram176.checkToFrom row23068Orientation.signs (fun _ => false) box23068_14_gram175_left = true :=
  Tree.checkToFrom_close_eq box23068_14_gram176_run (by decide +kernel)

private def box23068_14_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_14_gram175_right.bind (run row23068Orientation.signs 26 0x71a881a77194a174a154a5735473875374537532713273214321a3b842977194547374537532b351435192317321325021505310))).map Grid.toRows)
private def box23068_14_gram177_run0 : Option (Grid 12) := box23068_14_gram177_run0Rows.map Grid.ofRows
private theorem box23068_14_gram177_run0_eq : (box23068_14_gram175_right.bind (run row23068Orientation.signs 26 0x71a881a77194a174a154a5735473875374537532713273214321a3b842977194547374537532b351435192317321325021505310)) = box23068_14_gram177_run0 := by decide +kernel

private theorem box23068_14_gram177_run : box23068_14_gram175_right.bind (run row23068Orientation.signs 26 0x71a881a77194a174a154a5735473875374537532713273214321a3b842977194547374537532b351435192317321325021505310) = box23068_14_gram177_run0 :=
  box23068_14_gram177_run0_eq

def box23068_14_gram177 : Tree 12 := .close 26 0x71a881a77194a174a154a5735473875374537532713273214321a3b842977194547374537532b351435192317321325021505310
private theorem box23068_14_gram177_checked : box23068_14_gram177.checkToFrom row23068Orientation.signs (fun _ => false) box23068_14_gram175_right = true :=
  Tree.checkToFrom_close_eq box23068_14_gram177_run (by decide +kernel)

def box23068_14_gram175 : Tree 12 := .split 44 0x719474b1b781b751719474b1b781b751719474b1b781b751719474b154b1b781b751b460719474b140b1b781b751b460719474b140b1b460719474b1b75140b1b7817194875385b191b0b96081b5b753745354b1b051b310 0 5 (203958529549417) box23068_14_gram176 box23068_14_gram177
private theorem box23068_14_gram175_checked : box23068_14_gram175.checkToFrom row23068Orientation.signs (fun _ => false) box23068_14_gram171_right = true :=
  Tree.checkToFrom_split_eq box23068_14_gram175_run box23068_14_gram175_left_eq box23068_14_gram175_right_eq box23068_14_gram176_checked box23068_14_gram177_checked

def box23068_14_gram171 : Tree 12 := .split 14 0x7532713265103210215361b0b460321061b52153b051325021505310 1 11 (104427669013725) box23068_14_gram172 box23068_14_gram175
private theorem box23068_14_gram171_checked : box23068_14_gram171.checkToFrom row23068Orientation.signs (fun _ => false) box23068_14_gram163_right = true :=
  Tree.checkToFrom_split_eq box23068_14_gram171_run box23068_14_gram171_left_eq box23068_14_gram171_right_eq box23068_14_gram172_checked box23068_14_gram175_checked

def box23068_14_gram163 : Tree 12 := .split 3 0x438181b5ba81 0 5 (198587637356329) box23068_14_gram164 box23068_14_gram171
theorem box23068_14_gram163_checked : box23068_14_gram163.checkToFrom row23068Orientation.signs (fun _ => false) box23068_14_gram145_right = true :=
  Tree.checkToFrom_split_eq box23068_14_gram163_run box23068_14_gram163_left_eq box23068_14_gram163_right_eq box23068_14_gram164_checked box23068_14_gram171_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
