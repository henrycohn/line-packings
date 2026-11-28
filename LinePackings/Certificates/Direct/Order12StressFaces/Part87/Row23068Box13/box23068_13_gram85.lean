module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row23068Box13.Bounds

/-! # Gram checks for row 23068 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23068_13_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram77_right.bind (run row23068Orientation.signs 10 0x3210215375327132321021537460321021505310))).map Grid.toRows)
private def box23068_13_gram85_run0 : Option (Grid 12) := box23068_13_gram85_run0Rows.map Grid.ofRows
private theorem box23068_13_gram85_run0_eq : (box23068_13_gram77_right.bind (run row23068Orientation.signs 10 0x3210215375327132321021537460321021505310)) = box23068_13_gram85_run0 := by decide +kernel

private theorem box23068_13_gram85_run : box23068_13_gram77_right.bind (run row23068Orientation.signs 10 0x3210215375327132321021537460321021505310) = box23068_13_gram85_run0 :=
  box23068_13_gram85_run0_eq

private def box23068_13_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_13_gram85_run0 0 0 1 11 (77004384623842) false).map Grid.toRows)
private def box23068_13_gram85_left : Option (Grid 12) := box23068_13_gram85_leftRows.map Grid.ofRows
private theorem box23068_13_gram85_left_eq : splitChild? row23068Orientation.signs box23068_13_gram85_run0 0 0 1 11 (77004384623842) false = box23068_13_gram85_left := by decide +kernel

private def box23068_13_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_13_gram85_run0 0 0 1 11 (77004384623842) true).map Grid.toRows)
private def box23068_13_gram85_right : Option (Grid 12) := box23068_13_gram85_rightRows.map Grid.ofRows
private theorem box23068_13_gram85_right_eq : splitChild? row23068Orientation.signs box23068_13_gram85_run0 0 0 1 11 (77004384623842) true = box23068_13_gram85_right := by decide +kernel

private def box23068_13_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram85_left.bind (run row23068Orientation.signs 32 0x71944273745354b1435154314390b46054b14051b46054b1405154314390b46040515431439054b1405154314390b4604051543143514297b76254b1923143b091b0b960b460b310b251b051))).map Grid.toRows)
private def box23068_13_gram86_run0 : Option (Grid 12) := box23068_13_gram86_run0Rows.map Grid.ofRows
private theorem box23068_13_gram86_run0_eq : (box23068_13_gram85_left.bind (run row23068Orientation.signs 32 0x71944273745354b1435154314390b46054b14051b46054b1405154314390b46040515431439054b1405154314390b4604051543143514297b76254b1923143b091b0b960b460b310b251b051)) = box23068_13_gram86_run0 := by decide +kernel

private def box23068_13_gram86_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram86_run0.bind (run row23068Orientation.signs 6 0x71944273745354b143515431))).map Grid.toRows)
private def box23068_13_gram86_run32 : Option (Grid 12) := box23068_13_gram86_run32Rows.map Grid.ofRows
private theorem box23068_13_gram86_run32_eq : (box23068_13_gram86_run0.bind (run row23068Orientation.signs 6 0x71944273745354b143515431)) = box23068_13_gram86_run32 := by decide +kernel

private theorem box23068_13_gram86_run : box23068_13_gram85_left.bind (run row23068Orientation.signs 38 0x71944273745354b1435154314390b46054b14051b46054b1405154314390b46040515431439054b1405154314390b4604051543143514297b76254b1923143b091b0b960b460b310b251b051) = box23068_13_gram86_run32 :=
  run_from_eq row23068Orientation.signs 32 6 0x71944273745354b1435154314390b46054b14051b46054b1405154314390b46040515431439054b1405154314390b4604051543143514297b76254b1923143b091b0b960b460b310b251b051 box23068_13_gram86_run0_eq (box23068_13_gram86_run32_eq)

private def box23068_13_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_13_gram86_run32 0 0 0 5 (203589593953930) false).map Grid.toRows)
private def box23068_13_gram86_left : Option (Grid 12) := box23068_13_gram86_leftRows.map Grid.ofRows
private theorem box23068_13_gram86_left_eq : splitChild? row23068Orientation.signs box23068_13_gram86_run32 0 0 0 5 (203589593953930) false = box23068_13_gram86_left := by decide +kernel

private def box23068_13_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_13_gram86_run32 0 0 0 5 (203589593953930) true).map Grid.toRows)
private def box23068_13_gram86_right : Option (Grid 12) := box23068_13_gram86_rightRows.map Grid.ofRows
private theorem box23068_13_gram86_right_eq : splitChild? row23068Orientation.signs box23068_13_gram86_run32 0 0 0 5 (203589593953930) true = box23068_13_gram86_right := by decide +kernel

private def box23068_13_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram86_left.bind (run row23068Orientation.signs 32 0xa273a2434231732143214390a3b8719442737432ba71b75140515421732143217194a1844273b732753274327132732143218430321042977194743280b1b351435192314231325021505310))).map Grid.toRows)
private def box23068_13_gram87_run0 : Option (Grid 12) := box23068_13_gram87_run0Rows.map Grid.ofRows
private theorem box23068_13_gram87_run0_eq : (box23068_13_gram86_left.bind (run row23068Orientation.signs 32 0xa273a2434231732143214390a3b8719442737432ba71b75140515421732143217194a1844273b732753274327132732143218430321042977194743280b1b351435192314231325021505310)) = box23068_13_gram87_run0 := by decide +kernel

private def box23068_13_gram87_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram87_run0.bind (run row23068Orientation.signs 6 0xa273a2434231732143214390))).map Grid.toRows)
private def box23068_13_gram87_run32 : Option (Grid 12) := box23068_13_gram87_run32Rows.map Grid.ofRows
private theorem box23068_13_gram87_run32_eq : (box23068_13_gram87_run0.bind (run row23068Orientation.signs 6 0xa273a2434231732143214390)) = box23068_13_gram87_run32 := by decide +kernel

private theorem box23068_13_gram87_run : box23068_13_gram86_left.bind (run row23068Orientation.signs 38 0xa273a2434231732143214390a3b8719442737432ba71b75140515421732143217194a1844273b732753274327132732143218430321042977194743280b1b351435192314231325021505310) = box23068_13_gram87_run32 :=
  run_from_eq row23068Orientation.signs 32 6 0xa273a2434231732143214390a3b8719442737432ba71b75140515421732143217194a1844273b732753274327132732143218430321042977194743280b1b351435192314231325021505310 box23068_13_gram87_run0_eq (box23068_13_gram87_run32_eq)

def box23068_13_gram87 : Tree 12 := .close 38 0xa273a2434231732143214390a3b8719442737432ba71b75140515421732143217194a1844273b732753274327132732143218430321042977194743280b1b351435192314231325021505310
private theorem box23068_13_gram87_checked : box23068_13_gram87.checkToFrom row23068Orientation.signs (fun _ => false) box23068_13_gram86_left = true :=
  Tree.checkToFrom_close_eq box23068_13_gram87_run (by decide +kernel)

private def box23068_13_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram86_right.bind (run row23068Orientation.signs 26 0x70527032327175317031719474537532547154317321432143903210719442737453753271324351405154317321325021505310))).map Grid.toRows)
private def box23068_13_gram88_run0 : Option (Grid 12) := box23068_13_gram88_run0Rows.map Grid.ofRows
private theorem box23068_13_gram88_run0_eq : (box23068_13_gram86_right.bind (run row23068Orientation.signs 26 0x70527032327175317031719474537532547154317321432143903210719442737453753271324351405154317321325021505310)) = box23068_13_gram88_run0 := by decide +kernel

private theorem box23068_13_gram88_run : box23068_13_gram86_right.bind (run row23068Orientation.signs 26 0x70527032327175317031719474537532547154317321432143903210719442737453753271324351405154317321325021505310) = box23068_13_gram88_run0 :=
  box23068_13_gram88_run0_eq

def box23068_13_gram88 : Tree 12 := .close 26 0x70527032327175317031719474537532547154317321432143903210719442737453753271324351405154317321325021505310
private theorem box23068_13_gram88_checked : box23068_13_gram88.checkToFrom row23068Orientation.signs (fun _ => false) box23068_13_gram86_right = true :=
  Tree.checkToFrom_close_eq box23068_13_gram88_run (by decide +kernel)

def box23068_13_gram86 : Tree 12 := .split 38 0x71944273745354b1435154314390b46054b14051b46054b1405154314390b46040515431439054b1405154314390b4604051543143514297b76254b1923143b091b0b960b460b310b251b051 0 5 (203589593953930) box23068_13_gram87 box23068_13_gram88
private theorem box23068_13_gram86_checked : box23068_13_gram86.checkToFrom row23068Orientation.signs (fun _ => false) box23068_13_gram85_left = true :=
  Tree.checkToFrom_split_eq box23068_13_gram86_run box23068_13_gram86_left_eq box23068_13_gram86_right_eq box23068_13_gram87_checked box23068_13_gram88_checked

private def box23068_13_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram85_right.bind (run row23068Orientation.signs 31 0x4273745354b143514390b46054b14051b46054b14051b4604297745354b1435140514390b460b76254b140b1923143b091b0b960b460ba81b351b251b051))).map Grid.toRows)
private def box23068_13_gram89_run0 : Option (Grid 12) := box23068_13_gram89_run0Rows.map Grid.ofRows
private theorem box23068_13_gram89_run0_eq : (box23068_13_gram85_right.bind (run row23068Orientation.signs 31 0x4273745354b143514390b46054b14051b46054b14051b4604297745354b1435140514390b460b76254b140b1923143b091b0b960b460ba81b351b251b051)) = box23068_13_gram89_run0 := by decide +kernel

private theorem box23068_13_gram89_run : box23068_13_gram85_right.bind (run row23068Orientation.signs 31 0x4273745354b143514390b46054b14051b46054b14051b4604297745354b1435140514390b460b76254b140b1923143b091b0b960b460ba81b351b251b051) = box23068_13_gram89_run0 :=
  box23068_13_gram89_run0_eq

private def box23068_13_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_13_gram89_run0 0 0 0 5 (203589593953930) false).map Grid.toRows)
private def box23068_13_gram89_left : Option (Grid 12) := box23068_13_gram89_leftRows.map Grid.ofRows
private theorem box23068_13_gram89_left_eq : splitChild? row23068Orientation.signs box23068_13_gram89_run0 0 0 0 5 (203589593953930) false = box23068_13_gram89_left := by decide +kernel

private def box23068_13_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23068Orientation.signs box23068_13_gram89_run0 0 0 0 5 (203589593953930) true).map Grid.toRows)
private def box23068_13_gram89_right : Option (Grid 12) := box23068_13_gram89_rightRows.map Grid.ofRows
private theorem box23068_13_gram89_right_eq : splitChild? row23068Orientation.signs box23068_13_gram89_run0 0 0 0 5 (203589593953930) true = box23068_13_gram89_right := by decide +kernel

private def box23068_13_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram89_left.bind (run row23068Orientation.signs 32 0x42a3a2734231732143214390a3b87194427374537532543254b1ba71b7514051543173214321b4607194a184547342736052b732753284327432713242317321432165b043908430b310321042977194825380537432b251b05140515431923142314321325021505310))).map Grid.toRows)
private def box23068_13_gram90_run0 : Option (Grid 12) := box23068_13_gram90_run0Rows.map Grid.ofRows
private theorem box23068_13_gram90_run0_eq : (box23068_13_gram89_left.bind (run row23068Orientation.signs 32 0x42a3a2734231732143214390a3b87194427374537532543254b1ba71b7514051543173214321b4607194a184547342736052b732753284327432713242317321432165b043908430b310321042977194825380537432b251b05140515431923142314321325021505310)) = box23068_13_gram90_run0 := by decide +kernel

private def box23068_13_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram90_run0.bind (run row23068Orientation.signs 21 0x42a3a2734231732143214390a3b87194427374537532543254b1ba71b7514051543173214321b4607194))).map Grid.toRows)
private def box23068_13_gram90_run32 : Option (Grid 12) := box23068_13_gram90_run32Rows.map Grid.ofRows
private theorem box23068_13_gram90_run32_eq : (box23068_13_gram90_run0.bind (run row23068Orientation.signs 21 0x42a3a2734231732143214390a3b87194427374537532543254b1ba71b7514051543173214321b4607194)) = box23068_13_gram90_run32 := by decide +kernel

private theorem box23068_13_gram90_run : box23068_13_gram89_left.bind (run row23068Orientation.signs 53 0x42a3a2734231732143214390a3b87194427374537532543254b1ba71b7514051543173214321b4607194a184547342736052b732753284327432713242317321432165b043908430b310321042977194825380537432b251b05140515431923142314321325021505310) = box23068_13_gram90_run32 :=
  run_from_eq row23068Orientation.signs 32 21 0x42a3a2734231732143214390a3b87194427374537532543254b1ba71b7514051543173214321b4607194a184547342736052b732753284327432713242317321432165b043908430b310321042977194825380537432b251b05140515431923142314321325021505310 box23068_13_gram90_run0_eq (box23068_13_gram90_run32_eq)

def box23068_13_gram90 : Tree 12 := .close 53 0x42a3a2734231732143214390a3b87194427374537532543254b1ba71b7514051543173214321b4607194a184547342736052b732753284327432713242317321432165b043908430b310321042977194825380537432b251b05140515431923142314321325021505310
private theorem box23068_13_gram90_checked : box23068_13_gram90.checkToFrom row23068Orientation.signs (fun _ => false) box23068_13_gram89_left = true :=
  Tree.checkToFrom_close_eq box23068_13_gram90_run (by decide +kernel)

private def box23068_13_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram89_right.bind (run row23068Orientation.signs 32 0xa583a573a342753285b1a271327173214321a3b87194a174a27342737453815375325432713285b1ba7154314231b7217321432143903210a3b842977194a18474538153b73275327132b351b25140515431923143213250215084305310))).map Grid.toRows)
private def box23068_13_gram91_run0 : Option (Grid 12) := box23068_13_gram91_run0Rows.map Grid.ofRows
private theorem box23068_13_gram91_run0_eq : (box23068_13_gram89_right.bind (run row23068Orientation.signs 32 0xa583a573a342753285b1a271327173214321a3b87194a174a27342737453815375325432713285b1ba7154314231b7217321432143903210a3b842977194a18474538153b73275327132b351b25140515431923143213250215084305310)) = box23068_13_gram91_run0 := by decide +kernel

private def box23068_13_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23068_13_gram91_run0.bind (run row23068Orientation.signs 15 0xa583a573a342753285b1a271327173214321a3b87194a174a27342737453))).map Grid.toRows)
private def box23068_13_gram91_run32 : Option (Grid 12) := box23068_13_gram91_run32Rows.map Grid.ofRows
private theorem box23068_13_gram91_run32_eq : (box23068_13_gram91_run0.bind (run row23068Orientation.signs 15 0xa583a573a342753285b1a271327173214321a3b87194a174a27342737453)) = box23068_13_gram91_run32 := by decide +kernel

private theorem box23068_13_gram91_run : box23068_13_gram89_right.bind (run row23068Orientation.signs 47 0xa583a573a342753285b1a271327173214321a3b87194a174a27342737453815375325432713285b1ba7154314231b7217321432143903210a3b842977194a18474538153b73275327132b351b25140515431923143213250215084305310) = box23068_13_gram91_run32 :=
  run_from_eq row23068Orientation.signs 32 15 0xa583a573a342753285b1a271327173214321a3b87194a174a27342737453815375325432713285b1ba7154314231b7217321432143903210a3b842977194a18474538153b73275327132b351b25140515431923143213250215084305310 box23068_13_gram91_run0_eq (box23068_13_gram91_run32_eq)

def box23068_13_gram91 : Tree 12 := .close 47 0xa583a573a342753285b1a271327173214321a3b87194a174a27342737453815375325432713285b1ba7154314231b7217321432143903210a3b842977194a18474538153b73275327132b351b25140515431923143213250215084305310
private theorem box23068_13_gram91_checked : box23068_13_gram91.checkToFrom row23068Orientation.signs (fun _ => false) box23068_13_gram89_right = true :=
  Tree.checkToFrom_close_eq box23068_13_gram91_run (by decide +kernel)

def box23068_13_gram89 : Tree 12 := .split 31 0x4273745354b143514390b46054b14051b46054b14051b4604297745354b1435140514390b460b76254b140b1923143b091b0b960b460ba81b351b251b051 0 5 (203589593953930) box23068_13_gram90 box23068_13_gram91
private theorem box23068_13_gram89_checked : box23068_13_gram89.checkToFrom row23068Orientation.signs (fun _ => false) box23068_13_gram85_right = true :=
  Tree.checkToFrom_split_eq box23068_13_gram89_run box23068_13_gram89_left_eq box23068_13_gram89_right_eq box23068_13_gram90_checked box23068_13_gram91_checked

def box23068_13_gram85 : Tree 12 := .split 10 0x3210215375327132321021537460321021505310 1 11 (77004384623842) box23068_13_gram86 box23068_13_gram89
theorem box23068_13_gram85_checked : box23068_13_gram85.checkToFrom row23068Orientation.signs (fun _ => false) box23068_13_gram77_right = true :=
  Tree.checkToFrom_split_eq box23068_13_gram85_run box23068_13_gram85_left_eq box23068_13_gram85_right_eq box23068_13_gram86_checked box23068_13_gram89_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
