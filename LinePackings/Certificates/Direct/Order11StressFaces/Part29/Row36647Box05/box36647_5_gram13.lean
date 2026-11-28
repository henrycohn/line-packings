module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box05.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box05.Bounds

/-! # Gram checks for row 36647 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram5_right.bind (run row36647Orientation.signs 3 0x21a6a2656152))).map Grid.toRows)
private def box36647_5_gram13_run0 : Option (Grid 11) := box36647_5_gram13_run0Rows.map Grid.ofRows
private theorem box36647_5_gram13_run0_eq : (box36647_5_gram5_right.bind (run row36647Orientation.signs 3 0x21a6a2656152)) = box36647_5_gram13_run0 := by decide +kernel

private theorem box36647_5_gram13_run : box36647_5_gram5_right.bind (run row36647Orientation.signs 3 0x21a6a2656152) = box36647_5_gram13_run0 :=
  box36647_5_gram13_run0_eq

private def box36647_5_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram13_run0 0 0 4 5 (18046266511059) false).map Grid.toRows)
private def box36647_5_gram13_left : Option (Grid 11) := box36647_5_gram13_leftRows.map Grid.ofRows
private theorem box36647_5_gram13_left_eq : splitChild? row36647Orientation.signs box36647_5_gram13_run0 0 0 4 5 (18046266511059) false = box36647_5_gram13_left := by decide +kernel

private def box36647_5_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram13_run0 0 0 4 5 (18046266511059) true).map Grid.toRows)
private def box36647_5_gram13_right : Option (Grid 11) := box36647_5_gram13_rightRows.map Grid.ofRows
private theorem box36647_5_gram13_right_eq : splitChild? row36647Orientation.signs box36647_5_gram13_run0 0 0 4 5 (18046266511059) true = box36647_5_gram13_right := by decide +kernel

private def box36647_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram13_left.bind (run row36647Orientation.signs 2 0x9154a451))).map Grid.toRows)
private def box36647_5_gram14_run0 : Option (Grid 11) := box36647_5_gram14_run0Rows.map Grid.ofRows
private theorem box36647_5_gram14_run0_eq : (box36647_5_gram13_left.bind (run row36647Orientation.signs 2 0x9154a451)) = box36647_5_gram14_run0 := by decide +kernel

private theorem box36647_5_gram14_run : box36647_5_gram13_left.bind (run row36647Orientation.signs 2 0x9154a451) = box36647_5_gram14_run0 :=
  box36647_5_gram14_run0_eq

private def box36647_5_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram14_run0 0 0 4 6 (-171261116067001) false).map Grid.toRows)
private def box36647_5_gram14_left : Option (Grid 11) := box36647_5_gram14_leftRows.map Grid.ofRows
private theorem box36647_5_gram14_left_eq : splitChild? row36647Orientation.signs box36647_5_gram14_run0 0 0 4 6 (-171261116067001) false = box36647_5_gram14_left := by decide +kernel

private def box36647_5_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram14_run0 0 0 4 6 (-171261116067001) true).map Grid.toRows)
private def box36647_5_gram14_right : Option (Grid 11) := box36647_5_gram14_rightRows.map Grid.ofRows
private theorem box36647_5_gram14_right_eq : splitChild? row36647Orientation.signs box36647_5_gram14_run0 0 0 4 6 (-171261116067001) true = box36647_5_gram14_right := by decide +kernel

private def box36647_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram14_left.bind (run row36647Orientation.signs 8 0x43a8a465a45242a68564a45242a6426586946194))).map Grid.toRows)
private def box36647_5_gram15_run0 : Option (Grid 11) := box36647_5_gram15_run0Rows.map Grid.ofRows
private theorem box36647_5_gram15_run0_eq : (box36647_5_gram14_left.bind (run row36647Orientation.signs 8 0x43a8a465a45242a68564a45242a6426586946194)) = box36647_5_gram15_run0 := by decide +kernel

private def box36647_5_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram15_run0.bind (run row36647Orientation.signs 2 0x43a8a465))).map Grid.toRows)
private def box36647_5_gram15_run8 : Option (Grid 11) := box36647_5_gram15_run8Rows.map Grid.ofRows
private theorem box36647_5_gram15_run8_eq : (box36647_5_gram15_run0.bind (run row36647Orientation.signs 2 0x43a8a465)) = box36647_5_gram15_run8 := by decide +kernel

private theorem box36647_5_gram15_run : box36647_5_gram14_left.bind (run row36647Orientation.signs 10 0x43a8a465a45242a68564a45242a6426586946194) = box36647_5_gram15_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x43a8a465a45242a68564a45242a6426586946194 box36647_5_gram15_run0_eq (box36647_5_gram15_run8_eq)

private def box36647_5_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram15_run8 0 0 5 6 (69117883029706) false).map Grid.toRows)
private def box36647_5_gram15_left : Option (Grid 11) := box36647_5_gram15_leftRows.map Grid.ofRows
private theorem box36647_5_gram15_left_eq : splitChild? row36647Orientation.signs box36647_5_gram15_run8 0 0 5 6 (69117883029706) false = box36647_5_gram15_left := by decide +kernel

private def box36647_5_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram15_run8 0 0 5 6 (69117883029706) true).map Grid.toRows)
private def box36647_5_gram15_right : Option (Grid 11) := box36647_5_gram15_rightRows.map Grid.ofRows
private theorem box36647_5_gram15_right_eq : splitChild? row36647Orientation.signs box36647_5_gram15_run8 0 0 5 6 (69117883029706) true = box36647_5_gram15_right := by decide +kernel

private def box36647_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram15_left.bind (run row36647Orientation.signs 8 0x3210329882a69286318498648654827393724372874231203210725474923120321085a692a681a6a984a964312086a582a5a465a2654265216585646154))).map Grid.toRows)
private def box36647_5_gram16_run0 : Option (Grid 11) := box36647_5_gram16_run0Rows.map Grid.ofRows
private theorem box36647_5_gram16_run0_eq : (box36647_5_gram15_left.bind (run row36647Orientation.signs 8 0x3210329882a69286318498648654827393724372874231203210725474923120321085a692a681a6a984a964312086a582a5a465a2654265216585646154)) = box36647_5_gram16_run0 := by decide +kernel

private def box36647_5_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram16_run0.bind (run row36647Orientation.signs 8 0x3210329882a69286318498648654827393724372874231203210725474923120321085a692a681a6a984a9643120))).map Grid.toRows)
private def box36647_5_gram16_run8 : Option (Grid 11) := box36647_5_gram16_run8Rows.map Grid.ofRows
private theorem box36647_5_gram16_run8_eq : (box36647_5_gram16_run0.bind (run row36647Orientation.signs 8 0x3210329882a69286318498648654827393724372874231203210725474923120321085a692a681a6a984a9643120)) = box36647_5_gram16_run8 := by decide +kernel

private def box36647_5_gram16_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram16_run8.bind (run row36647Orientation.signs 8 0x3210329882a6928631849864865482739372437287423120321072547492))).map Grid.toRows)
private def box36647_5_gram16_run16 : Option (Grid 11) := box36647_5_gram16_run16Rows.map Grid.ofRows
private theorem box36647_5_gram16_run16_eq : (box36647_5_gram16_run8.bind (run row36647Orientation.signs 8 0x3210329882a6928631849864865482739372437287423120321072547492)) = box36647_5_gram16_run16 := by decide +kernel

private def box36647_5_gram16_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram16_run16.bind (run row36647Orientation.signs 7 0x3210329882a69286318498648654))).map Grid.toRows)
private def box36647_5_gram16_run24 : Option (Grid 11) := box36647_5_gram16_run24Rows.map Grid.ofRows
private theorem box36647_5_gram16_run24_eq : (box36647_5_gram16_run16.bind (run row36647Orientation.signs 7 0x3210329882a69286318498648654)) = box36647_5_gram16_run24 := by decide +kernel

private theorem box36647_5_gram16_run : box36647_5_gram15_left.bind (run row36647Orientation.signs 31 0x3210329882a69286318498648654827393724372874231203210725474923120321085a692a681a6a984a964312086a582a5a465a2654265216585646154) = box36647_5_gram16_run24 :=
  run_from_eq row36647Orientation.signs 8 23 0x3210329882a69286318498648654827393724372874231203210725474923120321085a692a681a6a984a964312086a582a5a465a2654265216585646154 box36647_5_gram16_run0_eq (run_from_eq row36647Orientation.signs 8 15 0x3210329882a69286318498648654827393724372874231203210725474923120321085a692a681a6a984a9643120 box36647_5_gram16_run8_eq (run_from_eq row36647Orientation.signs 8 7 0x3210329882a6928631849864865482739372437287423120321072547492 box36647_5_gram16_run16_eq (box36647_5_gram16_run24_eq)))

def box36647_5_gram16 : Tree 11 := .close 31 0x3210329882a69286318498648654827393724372874231203210725474923120321085a692a681a6a984a964312086a582a5a465a2654265216585646154
private theorem box36647_5_gram16_checked : box36647_5_gram16.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram15_left = true :=
  Tree.checkToFrom_close_eq box36647_5_gram16_run (by decide +kernel)

private def box36647_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram15_right.bind (run row36647Orientation.signs 8 0x43854375746576947453749253423210539795864385938243723120539785a682a695869864865476547254827374929382321085a682a69864875486547254879274923120321085a692a6a98498648654312085a682a642a686a5a465a26542652165))).map Grid.toRows)
private def box36647_5_gram17_run0 : Option (Grid 11) := box36647_5_gram17_run0Rows.map Grid.ofRows
private theorem box36647_5_gram17_run0_eq : (box36647_5_gram15_right.bind (run row36647Orientation.signs 8 0x43854375746576947453749253423210539795864385938243723120539785a682a695869864865476547254827374929382321085a682a69864875486547254879274923120321085a692a6a98498648654312085a682a642a686a5a465a26542652165)) = box36647_5_gram17_run0 := by decide +kernel

private def box36647_5_gram17_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram17_run0.bind (run row36647Orientation.signs 8 0x43854375746576947453749253423210539795864385938243723120539785a682a695869864865476547254827374929382321085a682a69864875486547254879274923120321085a692a6a984986486543120))).map Grid.toRows)
private def box36647_5_gram17_run8 : Option (Grid 11) := box36647_5_gram17_run8Rows.map Grid.ofRows
private theorem box36647_5_gram17_run8_eq : (box36647_5_gram17_run0.bind (run row36647Orientation.signs 8 0x43854375746576947453749253423210539795864385938243723120539785a682a695869864865476547254827374929382321085a682a69864875486547254879274923120321085a692a6a984986486543120)) = box36647_5_gram17_run8 := by decide +kernel

private def box36647_5_gram17_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram17_run8.bind (run row36647Orientation.signs 8 0x43854375746576947453749253423210539795864385938243723120539785a682a695869864865476547254827374929382321085a682a6986487548654725487927492))).map Grid.toRows)
private def box36647_5_gram17_run16 : Option (Grid 11) := box36647_5_gram17_run16Rows.map Grid.ofRows
private theorem box36647_5_gram17_run16_eq : (box36647_5_gram17_run8.bind (run row36647Orientation.signs 8 0x43854375746576947453749253423210539795864385938243723120539785a682a695869864865476547254827374929382321085a682a6986487548654725487927492)) = box36647_5_gram17_run16 := by decide +kernel

private def box36647_5_gram17_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram17_run16.bind (run row36647Orientation.signs 8 0x43854375746576947453749253423210539795864385938243723120539785a682a6958698648654765472548273749293823210))).map Grid.toRows)
private def box36647_5_gram17_run24 : Option (Grid 11) := box36647_5_gram17_run24Rows.map Grid.ofRows
private theorem box36647_5_gram17_run24_eq : (box36647_5_gram17_run16.bind (run row36647Orientation.signs 8 0x43854375746576947453749253423210539795864385938243723120539785a682a6958698648654765472548273749293823210)) = box36647_5_gram17_run24 := by decide +kernel

private def box36647_5_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram17_run24.bind (run row36647Orientation.signs 8 0x43854375746576947453749253423210539795864385938243723120539785a682a69586))).map Grid.toRows)
private def box36647_5_gram17_run32 : Option (Grid 11) := box36647_5_gram17_run32Rows.map Grid.ofRows
private theorem box36647_5_gram17_run32_eq : (box36647_5_gram17_run24.bind (run row36647Orientation.signs 8 0x43854375746576947453749253423210539795864385938243723120539785a682a69586)) = box36647_5_gram17_run32 := by decide +kernel

private def box36647_5_gram17_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram17_run32.bind (run row36647Orientation.signs 8 0x4385437574657694745374925342321053979586))).map Grid.toRows)
private def box36647_5_gram17_run40 : Option (Grid 11) := box36647_5_gram17_run40Rows.map Grid.ofRows
private theorem box36647_5_gram17_run40_eq : (box36647_5_gram17_run32.bind (run row36647Orientation.signs 8 0x4385437574657694745374925342321053979586)) = box36647_5_gram17_run40 := by decide +kernel

private def box36647_5_gram17_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram17_run40.bind (run row36647Orientation.signs 2 0x43854375))).map Grid.toRows)
private def box36647_5_gram17_run48 : Option (Grid 11) := box36647_5_gram17_run48Rows.map Grid.ofRows
private theorem box36647_5_gram17_run48_eq : (box36647_5_gram17_run40.bind (run row36647Orientation.signs 2 0x43854375)) = box36647_5_gram17_run48 := by decide +kernel

private theorem box36647_5_gram17_run : box36647_5_gram15_right.bind (run row36647Orientation.signs 50 0x43854375746576947453749253423210539795864385938243723120539785a682a695869864865476547254827374929382321085a682a69864875486547254879274923120321085a692a6a98498648654312085a682a642a686a5a465a26542652165) = box36647_5_gram17_run48 :=
  run_from_eq row36647Orientation.signs 8 42 0x43854375746576947453749253423210539795864385938243723120539785a682a695869864865476547254827374929382321085a682a69864875486547254879274923120321085a692a6a98498648654312085a682a642a686a5a465a26542652165 box36647_5_gram17_run0_eq (run_from_eq row36647Orientation.signs 8 34 0x43854375746576947453749253423210539795864385938243723120539785a682a695869864865476547254827374929382321085a682a69864875486547254879274923120321085a692a6a984986486543120 box36647_5_gram17_run8_eq (run_from_eq row36647Orientation.signs 8 26 0x43854375746576947453749253423210539795864385938243723120539785a682a695869864865476547254827374929382321085a682a6986487548654725487927492 box36647_5_gram17_run16_eq (run_from_eq row36647Orientation.signs 8 18 0x43854375746576947453749253423210539795864385938243723120539785a682a6958698648654765472548273749293823210 box36647_5_gram17_run24_eq (run_from_eq row36647Orientation.signs 8 10 0x43854375746576947453749253423210539795864385938243723120539785a682a69586 box36647_5_gram17_run32_eq (run_from_eq row36647Orientation.signs 8 2 0x4385437574657694745374925342321053979586 box36647_5_gram17_run40_eq (box36647_5_gram17_run48_eq))))))

def box36647_5_gram17 : Tree 11 := .close 50 0x43854375746576947453749253423210539795864385938243723120539785a682a695869864865476547254827374929382321085a682a69864875486547254879274923120321085a692a6a98498648654312085a682a642a686a5a465a26542652165
private theorem box36647_5_gram17_checked : box36647_5_gram17.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram15_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram17_run (by decide +kernel)

def box36647_5_gram15 : Tree 11 := .split 10 0x43a8a465a45242a68564a45242a6426586946194 5 6 (69117883029706) box36647_5_gram16 box36647_5_gram17
private theorem box36647_5_gram15_checked : box36647_5_gram15.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram14_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram15_run box36647_5_gram15_left_eq box36647_5_gram15_right_eq box36647_5_gram16_checked box36647_5_gram17_checked

private def box36647_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram14_right.bind (run row36647Orientation.signs 8 0x32103120321031203210312021a686a5619498648564))).map Grid.toRows)
private def box36647_5_gram18_run0 : Option (Grid 11) := box36647_5_gram18_run0Rows.map Grid.ofRows
private theorem box36647_5_gram18_run0_eq : (box36647_5_gram14_right.bind (run row36647Orientation.signs 8 0x32103120321031203210312021a686a5619498648564)) = box36647_5_gram18_run0 := by decide +kernel

private def box36647_5_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram18_run0.bind (run row36647Orientation.signs 3 0x321031203210))).map Grid.toRows)
private def box36647_5_gram18_run8 : Option (Grid 11) := box36647_5_gram18_run8Rows.map Grid.ofRows
private theorem box36647_5_gram18_run8_eq : (box36647_5_gram18_run0.bind (run row36647Orientation.signs 3 0x321031203210)) = box36647_5_gram18_run8 := by decide +kernel

private theorem box36647_5_gram18_run : box36647_5_gram14_right.bind (run row36647Orientation.signs 11 0x32103120321031203210312021a686a5619498648564) = box36647_5_gram18_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x32103120321031203210312021a686a5619498648564 box36647_5_gram18_run0_eq (box36647_5_gram18_run8_eq)

private def box36647_5_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram18_run8 0 0 5 6 (69117883029706) false).map Grid.toRows)
private def box36647_5_gram18_left : Option (Grid 11) := box36647_5_gram18_leftRows.map Grid.ofRows
private theorem box36647_5_gram18_left_eq : splitChild? row36647Orientation.signs box36647_5_gram18_run8 0 0 5 6 (69117883029706) false = box36647_5_gram18_left := by decide +kernel

private def box36647_5_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram18_run8 0 0 5 6 (69117883029706) true).map Grid.toRows)
private def box36647_5_gram18_right : Option (Grid 11) := box36647_5_gram18_rightRows.map Grid.ofRows
private theorem box36647_5_gram18_right_eq : splitChild? row36647Orientation.signs box36647_5_gram18_run8 0 0 5 6 (69117883029706) true = box36647_5_gram18_right := by decide +kernel

private def box36647_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram18_left.bind (run row36647Orientation.signs 8 0x8073879280927092907290626051927082a95097928695747254708382737492809260929072874282a97496928676547254708382738092874274967654725482737692874274967654725482737692874274967654725476927492904182a992a6a984a964986486a14051502182a5a465a2654265216581949564856491646152))).map Grid.toRows)
private def box36647_5_gram19_run0 : Option (Grid 11) := box36647_5_gram19_run0Rows.map Grid.ofRows
private theorem box36647_5_gram19_run0_eq : (box36647_5_gram18_left.bind (run row36647Orientation.signs 8 0x8073879280927092907290626051927082a95097928695747254708382737492809260929072874282a97496928676547254708382738092874274967654725482737692874274967654725482737692874274967654725476927492904182a992a6a984a964986486a14051502182a5a465a2654265216581949564856491646152)) = box36647_5_gram19_run0 := by decide +kernel

private def box36647_5_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram19_run0.bind (run row36647Orientation.signs 8 0x8073879280927092907290626051927082a95097928695747254708382737492809260929072874282a97496928676547254708382738092874274967654725482737692874274967654725482737692874274967654725476927492904182a992a6a984a964986486a14051502182a5a465))).map Grid.toRows)
private def box36647_5_gram19_run8 : Option (Grid 11) := box36647_5_gram19_run8Rows.map Grid.ofRows
private theorem box36647_5_gram19_run8_eq : (box36647_5_gram19_run0.bind (run row36647Orientation.signs 8 0x8073879280927092907290626051927082a95097928695747254708382737492809260929072874282a97496928676547254708382738092874274967654725482737692874274967654725482737692874274967654725476927492904182a992a6a984a964986486a14051502182a5a465)) = box36647_5_gram19_run8 := by decide +kernel

private def box36647_5_gram19_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram19_run8.bind (run row36647Orientation.signs 8 0x8073879280927092907290626051927082a95097928695747254708382737492809260929072874282a97496928676547254708382738092874274967654725482737692874274967654725482737692874274967654725476927492904182a992a6))).map Grid.toRows)
private def box36647_5_gram19_run16 : Option (Grid 11) := box36647_5_gram19_run16Rows.map Grid.ofRows
private theorem box36647_5_gram19_run16_eq : (box36647_5_gram19_run8.bind (run row36647Orientation.signs 8 0x8073879280927092907290626051927082a95097928695747254708382737492809260929072874282a97496928676547254708382738092874274967654725482737692874274967654725482737692874274967654725476927492904182a992a6)) = box36647_5_gram19_run16 := by decide +kernel

private def box36647_5_gram19_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram19_run16.bind (run row36647Orientation.signs 8 0x8073879280927092907290626051927082a95097928695747254708382737492809260929072874282a974969286765472547083827380928742749676547254827376928742749676547254827376928742))).map Grid.toRows)
private def box36647_5_gram19_run24 : Option (Grid 11) := box36647_5_gram19_run24Rows.map Grid.ofRows
private theorem box36647_5_gram19_run24_eq : (box36647_5_gram19_run16.bind (run row36647Orientation.signs 8 0x8073879280927092907290626051927082a95097928695747254708382737492809260929072874282a974969286765472547083827380928742749676547254827376928742749676547254827376928742)) = box36647_5_gram19_run24 := by decide +kernel

private def box36647_5_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram19_run24.bind (run row36647Orientation.signs 8 0x8073879280927092907290626051927082a95097928695747254708382737492809260929072874282a9749692867654725470838273809287427496765472548273))).map Grid.toRows)
private def box36647_5_gram19_run32 : Option (Grid 11) := box36647_5_gram19_run32Rows.map Grid.ofRows
private theorem box36647_5_gram19_run32_eq : (box36647_5_gram19_run24.bind (run row36647Orientation.signs 8 0x8073879280927092907290626051927082a95097928695747254708382737492809260929072874282a9749692867654725470838273809287427496765472548273)) = box36647_5_gram19_run32 := by decide +kernel

private def box36647_5_gram19_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram19_run32.bind (run row36647Orientation.signs 8 0x8073879280927092907290626051927082a95097928695747254708382737492809260929072874282a97496928676547254))).map Grid.toRows)
private def box36647_5_gram19_run40 : Option (Grid 11) := box36647_5_gram19_run40Rows.map Grid.ofRows
private theorem box36647_5_gram19_run40_eq : (box36647_5_gram19_run32.bind (run row36647Orientation.signs 8 0x8073879280927092907290626051927082a95097928695747254708382737492809260929072874282a97496928676547254)) = box36647_5_gram19_run40 := by decide +kernel

private def box36647_5_gram19_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram19_run40.bind (run row36647Orientation.signs 8 0x8073879280927092907290626051927082a950979286957472547083827374928092))).map Grid.toRows)
private def box36647_5_gram19_run48 : Option (Grid 11) := box36647_5_gram19_run48Rows.map Grid.ofRows
private theorem box36647_5_gram19_run48_eq : (box36647_5_gram19_run40.bind (run row36647Orientation.signs 8 0x8073879280927092907290626051927082a950979286957472547083827374928092)) = box36647_5_gram19_run48 := by decide +kernel

private def box36647_5_gram19_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram19_run48.bind (run row36647Orientation.signs 8 0x8073879280927092907290626051927082a9))).map Grid.toRows)
private def box36647_5_gram19_run56 : Option (Grid 11) := box36647_5_gram19_run56Rows.map Grid.ofRows
private theorem box36647_5_gram19_run56_eq : (box36647_5_gram19_run48.bind (run row36647Orientation.signs 8 0x8073879280927092907290626051927082a9)) = box36647_5_gram19_run56 := by decide +kernel

private def box36647_5_gram19_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram19_run56.bind (run row36647Orientation.signs 1 0x8073))).map Grid.toRows)
private def box36647_5_gram19_run64 : Option (Grid 11) := box36647_5_gram19_run64Rows.map Grid.ofRows
private theorem box36647_5_gram19_run64_eq : (box36647_5_gram19_run56.bind (run row36647Orientation.signs 1 0x8073)) = box36647_5_gram19_run64 := by decide +kernel

private theorem box36647_5_gram19_run : box36647_5_gram18_left.bind (run row36647Orientation.signs 65 0x8073879280927092907290626051927082a95097928695747254708382737492809260929072874282a97496928676547254708382738092874274967654725482737692874274967654725482737692874274967654725476927492904182a992a6a984a964986486a14051502182a5a465a2654265216581949564856491646152) = box36647_5_gram19_run64 :=
  run_from_eq row36647Orientation.signs 8 57 0x8073879280927092907290626051927082a95097928695747254708382737492809260929072874282a97496928676547254708382738092874274967654725482737692874274967654725482737692874274967654725476927492904182a992a6a984a964986486a14051502182a5a465a2654265216581949564856491646152 box36647_5_gram19_run0_eq (run_from_eq row36647Orientation.signs 8 49 0x8073879280927092907290626051927082a95097928695747254708382737492809260929072874282a97496928676547254708382738092874274967654725482737692874274967654725482737692874274967654725476927492904182a992a6a984a964986486a14051502182a5a465 box36647_5_gram19_run8_eq (run_from_eq row36647Orientation.signs 8 41 0x8073879280927092907290626051927082a95097928695747254708382737492809260929072874282a97496928676547254708382738092874274967654725482737692874274967654725482737692874274967654725476927492904182a992a6 box36647_5_gram19_run16_eq (run_from_eq row36647Orientation.signs 8 33 0x8073879280927092907290626051927082a95097928695747254708382737492809260929072874282a974969286765472547083827380928742749676547254827376928742749676547254827376928742 box36647_5_gram19_run24_eq (run_from_eq row36647Orientation.signs 8 25 0x8073879280927092907290626051927082a95097928695747254708382737492809260929072874282a9749692867654725470838273809287427496765472548273 box36647_5_gram19_run32_eq (run_from_eq row36647Orientation.signs 8 17 0x8073879280927092907290626051927082a95097928695747254708382737492809260929072874282a97496928676547254 box36647_5_gram19_run40_eq (run_from_eq row36647Orientation.signs 8 9 0x8073879280927092907290626051927082a950979286957472547083827374928092 box36647_5_gram19_run48_eq (run_from_eq row36647Orientation.signs 8 1 0x8073879280927092907290626051927082a9 box36647_5_gram19_run56_eq (box36647_5_gram19_run64_eq))))))))

def box36647_5_gram19 : Tree 11 := .close 65 0x8073879280927092907290626051927082a95097928695747254708382737492809260929072874282a97496928676547254708382738092874274967654725482737692874274967654725482737692874274967654725476927492904182a992a6a984a964986486a14051502182a5a465a2654265216581949564856491646152
private theorem box36647_5_gram19_checked : box36647_5_gram19.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram18_left = true :=
  Tree.checkToFrom_close_eq box36647_5_gram19_run (by decide +kernel)

private def box36647_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram18_right.bind (run row36647Orientation.signs 4 0xa265819491646152))).map Grid.toRows)
private def box36647_5_gram20_run0 : Option (Grid 11) := box36647_5_gram20_run0Rows.map Grid.ofRows
private theorem box36647_5_gram20_run0_eq : (box36647_5_gram18_right.bind (run row36647Orientation.signs 4 0xa265819491646152)) = box36647_5_gram20_run0 := by decide +kernel

private theorem box36647_5_gram20_run : box36647_5_gram18_right.bind (run row36647Orientation.signs 4 0xa265819491646152) = box36647_5_gram20_run0 :=
  box36647_5_gram20_run0_eq

private def box36647_5_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram20_run0 0 0 4 6 (-158493211937339) false).map Grid.toRows)
private def box36647_5_gram20_left : Option (Grid 11) := box36647_5_gram20_leftRows.map Grid.ofRows
private theorem box36647_5_gram20_left_eq : splitChild? row36647Orientation.signs box36647_5_gram20_run0 0 0 4 6 (-158493211937339) false = box36647_5_gram20_left := by decide +kernel

private def box36647_5_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram20_run0 0 0 4 6 (-158493211937339) true).map Grid.toRows)
private def box36647_5_gram20_right : Option (Grid 11) := box36647_5_gram20_rightRows.map Grid.ofRows
private theorem box36647_5_gram20_right_eq : splitChild? row36647Orientation.signs box36647_5_gram20_run0 0 0 4 6 (-158493211937339) true = box36647_5_gram20_right := by decide +kernel

private def box36647_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram20_left.bind (run row36647Orientation.signs 8 0x52105097708387928092904182a992a682a5a984a9649864856486a140515021a4652165869461949564))).map Grid.toRows)
private def box36647_5_gram21_run0 : Option (Grid 11) := box36647_5_gram21_run0Rows.map Grid.ofRows
private theorem box36647_5_gram21_run0_eq : (box36647_5_gram20_left.bind (run row36647Orientation.signs 8 0x52105097708387928092904182a992a682a5a984a9649864856486a140515021a4652165869461949564)) = box36647_5_gram21_run0 := by decide +kernel

private def box36647_5_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram21_run0.bind (run row36647Orientation.signs 8 0x52105097708387928092904182a992a682a5a984a96498648564))).map Grid.toRows)
private def box36647_5_gram21_run8 : Option (Grid 11) := box36647_5_gram21_run8Rows.map Grid.ofRows
private theorem box36647_5_gram21_run8_eq : (box36647_5_gram21_run0.bind (run row36647Orientation.signs 8 0x52105097708387928092904182a992a682a5a984a96498648564)) = box36647_5_gram21_run8 := by decide +kernel

private def box36647_5_gram21_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram21_run8.bind (run row36647Orientation.signs 5 0x52105097708387928092))).map Grid.toRows)
private def box36647_5_gram21_run16 : Option (Grid 11) := box36647_5_gram21_run16Rows.map Grid.ofRows
private theorem box36647_5_gram21_run16_eq : (box36647_5_gram21_run8.bind (run row36647Orientation.signs 5 0x52105097708387928092)) = box36647_5_gram21_run16 := by decide +kernel

private theorem box36647_5_gram21_run : box36647_5_gram20_left.bind (run row36647Orientation.signs 21 0x52105097708387928092904182a992a682a5a984a9649864856486a140515021a4652165869461949564) = box36647_5_gram21_run16 :=
  run_from_eq row36647Orientation.signs 8 13 0x52105097708387928092904182a992a682a5a984a9649864856486a140515021a4652165869461949564 box36647_5_gram21_run0_eq (run_from_eq row36647Orientation.signs 8 5 0x52105097708387928092904182a992a682a5a984a96498648564 box36647_5_gram21_run8_eq (box36647_5_gram21_run16_eq))

def box36647_5_gram21 : Tree 11 := .close 21 0x52105097708387928092904182a992a682a5a984a9649864856486a140515021a4652165869461949564
private theorem box36647_5_gram21_checked : box36647_5_gram21.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram20_left = true :=
  Tree.checkToFrom_close_eq box36647_5_gram21_run (by decide +kernel)

private def box36647_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram20_right.bind (run row36647Orientation.signs 8 0x52105097708387928092904182a992a6a964986486a14051502121a682a5a46561949564856491648164))).map Grid.toRows)
private def box36647_5_gram22_run0 : Option (Grid 11) := box36647_5_gram22_run0Rows.map Grid.ofRows
private theorem box36647_5_gram22_run0_eq : (box36647_5_gram20_right.bind (run row36647Orientation.signs 8 0x52105097708387928092904182a992a6a964986486a14051502121a682a5a46561949564856491648164)) = box36647_5_gram22_run0 := by decide +kernel

private def box36647_5_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram22_run0.bind (run row36647Orientation.signs 8 0x52105097708387928092904182a992a6a964986486a140515021))).map Grid.toRows)
private def box36647_5_gram22_run8 : Option (Grid 11) := box36647_5_gram22_run8Rows.map Grid.ofRows
private theorem box36647_5_gram22_run8_eq : (box36647_5_gram22_run0.bind (run row36647Orientation.signs 8 0x52105097708387928092904182a992a6a964986486a140515021)) = box36647_5_gram22_run8 := by decide +kernel

private def box36647_5_gram22_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram22_run8.bind (run row36647Orientation.signs 5 0x52105097708387928092))).map Grid.toRows)
private def box36647_5_gram22_run16 : Option (Grid 11) := box36647_5_gram22_run16Rows.map Grid.ofRows
private theorem box36647_5_gram22_run16_eq : (box36647_5_gram22_run8.bind (run row36647Orientation.signs 5 0x52105097708387928092)) = box36647_5_gram22_run16 := by decide +kernel

private theorem box36647_5_gram22_run : box36647_5_gram20_right.bind (run row36647Orientation.signs 21 0x52105097708387928092904182a992a6a964986486a14051502121a682a5a46561949564856491648164) = box36647_5_gram22_run16 :=
  run_from_eq row36647Orientation.signs 8 13 0x52105097708387928092904182a992a6a964986486a14051502121a682a5a46561949564856491648164 box36647_5_gram22_run0_eq (run_from_eq row36647Orientation.signs 8 5 0x52105097708387928092904182a992a6a964986486a140515021 box36647_5_gram22_run8_eq (box36647_5_gram22_run16_eq))

def box36647_5_gram22 : Tree 11 := .close 21 0x52105097708387928092904182a992a6a964986486a14051502121a682a5a46561949564856491648164
private theorem box36647_5_gram22_checked : box36647_5_gram22.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram20_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram22_run (by decide +kernel)

def box36647_5_gram20 : Tree 11 := .split 4 0xa265819491646152 4 6 (-158493211937339) box36647_5_gram21 box36647_5_gram22
private theorem box36647_5_gram20_checked : box36647_5_gram20.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram18_right = true :=
  Tree.checkToFrom_split_eq box36647_5_gram20_run box36647_5_gram20_left_eq box36647_5_gram20_right_eq box36647_5_gram21_checked box36647_5_gram22_checked

def box36647_5_gram18 : Tree 11 := .split 11 0x32103120321031203210312021a686a5619498648564 5 6 (69117883029706) box36647_5_gram19 box36647_5_gram20
private theorem box36647_5_gram18_checked : box36647_5_gram18.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram14_right = true :=
  Tree.checkToFrom_split_eq box36647_5_gram18_run box36647_5_gram18_left_eq box36647_5_gram18_right_eq box36647_5_gram19_checked box36647_5_gram20_checked

def box36647_5_gram14 : Tree 11 := .split 2 0x9154a451 4 6 (-171261116067001) box36647_5_gram15 box36647_5_gram18
private theorem box36647_5_gram14_checked : box36647_5_gram14.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram13_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram14_run box36647_5_gram14_left_eq box36647_5_gram14_right_eq box36647_5_gram15_checked box36647_5_gram18_checked

private def box36647_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram13_right.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_5_gram23_run0 : Option (Grid 11) := box36647_5_gram23_run0Rows.map Grid.ofRows
private theorem box36647_5_gram23_run0_eq : (box36647_5_gram13_right.bind (run row36647Orientation.signs 1 0x4251)) = box36647_5_gram23_run0 := by decide +kernel

private theorem box36647_5_gram23_run : box36647_5_gram13_right.bind (run row36647Orientation.signs 1 0x4251) = box36647_5_gram23_run0 :=
  box36647_5_gram23_run0_eq

private def box36647_5_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram23_run0 0 0 4 6 (-171261116067001) false).map Grid.toRows)
private def box36647_5_gram23_left : Option (Grid 11) := box36647_5_gram23_leftRows.map Grid.ofRows
private theorem box36647_5_gram23_left_eq : splitChild? row36647Orientation.signs box36647_5_gram23_run0 0 0 4 6 (-171261116067001) false = box36647_5_gram23_left := by decide +kernel

private def box36647_5_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram23_run0 0 0 4 6 (-171261116067001) true).map Grid.toRows)
private def box36647_5_gram23_right : Option (Grid 11) := box36647_5_gram23_rightRows.map Grid.ofRows
private theorem box36647_5_gram23_right_eq : splitChild? row36647Orientation.signs box36647_5_gram23_run0 0 0 4 6 (-171261116067001) true = box36647_5_gram23_right := by decide +kernel

private def box36647_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram23_left.bind (run row36647Orientation.signs 5 0x6194a45242a6a4968694))).map Grid.toRows)
private def box36647_5_gram24_run0 : Option (Grid 11) := box36647_5_gram24_run0Rows.map Grid.ofRows
private theorem box36647_5_gram24_run0_eq : (box36647_5_gram23_left.bind (run row36647Orientation.signs 5 0x6194a45242a6a4968694)) = box36647_5_gram24_run0 := by decide +kernel

private theorem box36647_5_gram24_run : box36647_5_gram23_left.bind (run row36647Orientation.signs 5 0x6194a45242a6a4968694) = box36647_5_gram24_run0 :=
  box36647_5_gram24_run0_eq

private def box36647_5_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram24_run0 0 0 5 6 (69117883029706) false).map Grid.toRows)
private def box36647_5_gram24_left : Option (Grid 11) := box36647_5_gram24_leftRows.map Grid.ofRows
private theorem box36647_5_gram24_left_eq : splitChild? row36647Orientation.signs box36647_5_gram24_run0 0 0 5 6 (69117883029706) false = box36647_5_gram24_left := by decide +kernel

private def box36647_5_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram24_run0 0 0 5 6 (69117883029706) true).map Grid.toRows)
private def box36647_5_gram24_right : Option (Grid 11) := box36647_5_gram24_rightRows.map Grid.ofRows
private theorem box36647_5_gram24_right_eq : splitChild? row36647Orientation.signs box36647_5_gram24_run0 0 0 5 6 (69117883029706) true = box36647_5_gram24_right := by decide +kernel

private def box36647_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram24_left.bind (run row36647Orientation.signs 8 0x3210312032103120321092a6216586a46194a96491543120a465a26521659564))).map Grid.toRows)
private def box36647_5_gram25_run0 : Option (Grid 11) := box36647_5_gram25_run0Rows.map Grid.ofRows
private theorem box36647_5_gram25_run0_eq : (box36647_5_gram24_left.bind (run row36647Orientation.signs 8 0x3210312032103120321092a6216586a46194a96491543120a465a26521659564)) = box36647_5_gram25_run0 := by decide +kernel

private def box36647_5_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram25_run0.bind (run row36647Orientation.signs 8 0x3210312032103120321092a6216586a4))).map Grid.toRows)
private def box36647_5_gram25_run8 : Option (Grid 11) := box36647_5_gram25_run8Rows.map Grid.ofRows
private theorem box36647_5_gram25_run8_eq : (box36647_5_gram25_run0.bind (run row36647Orientation.signs 8 0x3210312032103120321092a6216586a4)) = box36647_5_gram25_run8 := by decide +kernel

private theorem box36647_5_gram25_run : box36647_5_gram24_left.bind (run row36647Orientation.signs 16 0x3210312032103120321092a6216586a46194a96491543120a465a26521659564) = box36647_5_gram25_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x3210312032103120321092a6216586a46194a96491543120a465a26521659564 box36647_5_gram25_run0_eq (box36647_5_gram25_run8_eq)

private def box36647_5_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram25_run8 0 0 4 5 (30814170640721) false).map Grid.toRows)
private def box36647_5_gram25_left : Option (Grid 11) := box36647_5_gram25_leftRows.map Grid.ofRows
private theorem box36647_5_gram25_left_eq : splitChild? row36647Orientation.signs box36647_5_gram25_run8 0 0 4 5 (30814170640721) false = box36647_5_gram25_left := by decide +kernel

private def box36647_5_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram25_run8 0 0 4 5 (30814170640721) true).map Grid.toRows)
private def box36647_5_gram25_right : Option (Grid 11) := box36647_5_gram25_rightRows.map Grid.ofRows
private theorem box36647_5_gram25_right_eq : splitChild? row36647Orientation.signs box36647_5_gram25_run8 0 0 4 5 (30814170640721) true = box36647_5_gram25_right := by decide +kernel

private def box36647_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram25_left.bind (run row36647Orientation.signs 8 0x32103175537432747154749243825341312043a89286a384328482734372874243a882a6a384986486547254827374924372874243a885a682a686547254749285a686547254749285a692a6a984a9647495a46542654251))).map Grid.toRows)
private def box36647_5_gram26_run0 : Option (Grid 11) := box36647_5_gram26_run0Rows.map Grid.ofRows
private theorem box36647_5_gram26_run0_eq : (box36647_5_gram25_left.bind (run row36647Orientation.signs 8 0x32103175537432747154749243825341312043a89286a384328482734372874243a882a6a384986486547254827374924372874243a885a682a686547254749285a686547254749285a692a6a984a9647495a46542654251)) = box36647_5_gram26_run0 := by decide +kernel

private def box36647_5_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram26_run0.bind (run row36647Orientation.signs 8 0x32103175537432747154749243825341312043a89286a384328482734372874243a882a6a384986486547254827374924372874243a885a682a686547254749285a6865472547492))).map Grid.toRows)
private def box36647_5_gram26_run8 : Option (Grid 11) := box36647_5_gram26_run8Rows.map Grid.ofRows
private theorem box36647_5_gram26_run8_eq : (box36647_5_gram26_run0.bind (run row36647Orientation.signs 8 0x32103175537432747154749243825341312043a89286a384328482734372874243a882a6a384986486547254827374924372874243a885a682a686547254749285a6865472547492)) = box36647_5_gram26_run8 := by decide +kernel

private def box36647_5_gram26_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram26_run8.bind (run row36647Orientation.signs 8 0x32103175537432747154749243825341312043a89286a384328482734372874243a882a6a384986486547254827374924372874243a885a6))).map Grid.toRows)
private def box36647_5_gram26_run16 : Option (Grid 11) := box36647_5_gram26_run16Rows.map Grid.ofRows
private theorem box36647_5_gram26_run16_eq : (box36647_5_gram26_run8.bind (run row36647Orientation.signs 8 0x32103175537432747154749243825341312043a89286a384328482734372874243a882a6a384986486547254827374924372874243a885a6)) = box36647_5_gram26_run16 := by decide +kernel

private def box36647_5_gram26_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram26_run16.bind (run row36647Orientation.signs 8 0x32103175537432747154749243825341312043a89286a384328482734372874243a882a6a3849864))).map Grid.toRows)
private def box36647_5_gram26_run24 : Option (Grid 11) := box36647_5_gram26_run24Rows.map Grid.ofRows
private theorem box36647_5_gram26_run24_eq : (box36647_5_gram26_run16.bind (run row36647Orientation.signs 8 0x32103175537432747154749243825341312043a89286a384328482734372874243a882a6a3849864)) = box36647_5_gram26_run24 := by decide +kernel

private def box36647_5_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram26_run24.bind (run row36647Orientation.signs 8 0x32103175537432747154749243825341312043a89286a384))).map Grid.toRows)
private def box36647_5_gram26_run32 : Option (Grid 11) := box36647_5_gram26_run32Rows.map Grid.ofRows
private theorem box36647_5_gram26_run32_eq : (box36647_5_gram26_run24.bind (run row36647Orientation.signs 8 0x32103175537432747154749243825341312043a89286a384)) = box36647_5_gram26_run32 := by decide +kernel

private def box36647_5_gram26_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram26_run32.bind (run row36647Orientation.signs 4 0x3210317553743274))).map Grid.toRows)
private def box36647_5_gram26_run40 : Option (Grid 11) := box36647_5_gram26_run40Rows.map Grid.ofRows
private theorem box36647_5_gram26_run40_eq : (box36647_5_gram26_run32.bind (run row36647Orientation.signs 4 0x3210317553743274)) = box36647_5_gram26_run40 := by decide +kernel

private theorem box36647_5_gram26_run : box36647_5_gram25_left.bind (run row36647Orientation.signs 44 0x32103175537432747154749243825341312043a89286a384328482734372874243a882a6a384986486547254827374924372874243a885a682a686547254749285a686547254749285a692a6a984a9647495a46542654251) = box36647_5_gram26_run40 :=
  run_from_eq row36647Orientation.signs 8 36 0x32103175537432747154749243825341312043a89286a384328482734372874243a882a6a384986486547254827374924372874243a885a682a686547254749285a686547254749285a692a6a984a9647495a46542654251 box36647_5_gram26_run0_eq (run_from_eq row36647Orientation.signs 8 28 0x32103175537432747154749243825341312043a89286a384328482734372874243a882a6a384986486547254827374924372874243a885a682a686547254749285a6865472547492 box36647_5_gram26_run8_eq (run_from_eq row36647Orientation.signs 8 20 0x32103175537432747154749243825341312043a89286a384328482734372874243a882a6a384986486547254827374924372874243a885a6 box36647_5_gram26_run16_eq (run_from_eq row36647Orientation.signs 8 12 0x32103175537432747154749243825341312043a89286a384328482734372874243a882a6a3849864 box36647_5_gram26_run24_eq (run_from_eq row36647Orientation.signs 8 4 0x32103175537432747154749243825341312043a89286a384 box36647_5_gram26_run32_eq (box36647_5_gram26_run40_eq)))))

def box36647_5_gram26 : Tree 11 := .close 44 0x32103175537432747154749243825341312043a89286a384328482734372874243a882a6a384986486547254827374924372874243a885a682a686547254749285a686547254749285a692a6a984a9647495a46542654251
private theorem box36647_5_gram26_checked : box36647_5_gram26.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram25_left = true :=
  Tree.checkToFrom_close_eq box36647_5_gram26_run (by decide +kernel)

private def box36647_5_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram25_right.bind (run row36647Orientation.signs 8 0x435153413120537432747254749243825387928686a582a5986482738742854243a885a682a6a3848654827374924372874243a885a682a6a38486547254827374924372874285a68654725482737492874285a682a686547254749285a69254725474927495a465426595644251))).map Grid.toRows)
private def box36647_5_gram27_run0 : Option (Grid 11) := box36647_5_gram27_run0Rows.map Grid.ofRows
private theorem box36647_5_gram27_run0_eq : (box36647_5_gram25_right.bind (run row36647Orientation.signs 8 0x435153413120537432747254749243825387928686a582a5986482738742854243a885a682a6a3848654827374924372874243a885a682a6a38486547254827374924372874285a68654725482737492874285a682a686547254749285a69254725474927495a465426595644251)) = box36647_5_gram27_run0 := by decide +kernel

private def box36647_5_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram27_run0.bind (run row36647Orientation.signs 8 0x435153413120537432747254749243825387928686a582a5986482738742854243a885a682a6a3848654827374924372874243a885a682a6a38486547254827374924372874285a68654725482737492874285a682a686547254749285a6))).map Grid.toRows)
private def box36647_5_gram27_run8 : Option (Grid 11) := box36647_5_gram27_run8Rows.map Grid.ofRows
private theorem box36647_5_gram27_run8_eq : (box36647_5_gram27_run0.bind (run row36647Orientation.signs 8 0x435153413120537432747254749243825387928686a582a5986482738742854243a885a682a6a3848654827374924372874243a885a682a6a38486547254827374924372874285a68654725482737492874285a682a686547254749285a6)) = box36647_5_gram27_run8 := by decide +kernel

private def box36647_5_gram27_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram27_run8.bind (run row36647Orientation.signs 8 0x435153413120537432747254749243825387928686a582a5986482738742854243a885a682a6a3848654827374924372874243a885a682a6a38486547254827374924372874285a6865472548273))).map Grid.toRows)
private def box36647_5_gram27_run16 : Option (Grid 11) := box36647_5_gram27_run16Rows.map Grid.ofRows
private theorem box36647_5_gram27_run16_eq : (box36647_5_gram27_run8.bind (run row36647Orientation.signs 8 0x435153413120537432747254749243825387928686a582a5986482738742854243a885a682a6a3848654827374924372874243a885a682a6a38486547254827374924372874285a6865472548273)) = box36647_5_gram27_run16 := by decide +kernel

private def box36647_5_gram27_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram27_run16.bind (run row36647Orientation.signs 8 0x435153413120537432747254749243825387928686a582a5986482738742854243a885a682a6a3848654827374924372874243a885a682a6a38486547254))).map Grid.toRows)
private def box36647_5_gram27_run24 : Option (Grid 11) := box36647_5_gram27_run24Rows.map Grid.ofRows
private theorem box36647_5_gram27_run24_eq : (box36647_5_gram27_run16.bind (run row36647Orientation.signs 8 0x435153413120537432747254749243825387928686a582a5986482738742854243a885a682a6a3848654827374924372874243a885a682a6a38486547254)) = box36647_5_gram27_run24 := by decide +kernel

private def box36647_5_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram27_run24.bind (run row36647Orientation.signs 8 0x435153413120537432747254749243825387928686a582a5986482738742854243a885a682a6a384865482737492))).map Grid.toRows)
private def box36647_5_gram27_run32 : Option (Grid 11) := box36647_5_gram27_run32Rows.map Grid.ofRows
private theorem box36647_5_gram27_run32_eq : (box36647_5_gram27_run24.bind (run row36647Orientation.signs 8 0x435153413120537432747254749243825387928686a582a5986482738742854243a885a682a6a384865482737492)) = box36647_5_gram27_run32 := by decide +kernel

private def box36647_5_gram27_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram27_run32.bind (run row36647Orientation.signs 8 0x435153413120537432747254749243825387928686a582a5986482738742))).map Grid.toRows)
private def box36647_5_gram27_run40 : Option (Grid 11) := box36647_5_gram27_run40Rows.map Grid.ofRows
private theorem box36647_5_gram27_run40_eq : (box36647_5_gram27_run32.bind (run row36647Orientation.signs 8 0x435153413120537432747254749243825387928686a582a5986482738742)) = box36647_5_gram27_run40 := by decide +kernel

private def box36647_5_gram27_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram27_run40.bind (run row36647Orientation.signs 7 0x4351534131205374327472547492))).map Grid.toRows)
private def box36647_5_gram27_run48 : Option (Grid 11) := box36647_5_gram27_run48Rows.map Grid.ofRows
private theorem box36647_5_gram27_run48_eq : (box36647_5_gram27_run40.bind (run row36647Orientation.signs 7 0x4351534131205374327472547492)) = box36647_5_gram27_run48 := by decide +kernel

private theorem box36647_5_gram27_run : box36647_5_gram25_right.bind (run row36647Orientation.signs 55 0x435153413120537432747254749243825387928686a582a5986482738742854243a885a682a6a3848654827374924372874243a885a682a6a38486547254827374924372874285a68654725482737492874285a682a686547254749285a69254725474927495a465426595644251) = box36647_5_gram27_run48 :=
  run_from_eq row36647Orientation.signs 8 47 0x435153413120537432747254749243825387928686a582a5986482738742854243a885a682a6a3848654827374924372874243a885a682a6a38486547254827374924372874285a68654725482737492874285a682a686547254749285a69254725474927495a465426595644251 box36647_5_gram27_run0_eq (run_from_eq row36647Orientation.signs 8 39 0x435153413120537432747254749243825387928686a582a5986482738742854243a885a682a6a3848654827374924372874243a885a682a6a38486547254827374924372874285a68654725482737492874285a682a686547254749285a6 box36647_5_gram27_run8_eq (run_from_eq row36647Orientation.signs 8 31 0x435153413120537432747254749243825387928686a582a5986482738742854243a885a682a6a3848654827374924372874243a885a682a6a38486547254827374924372874285a6865472548273 box36647_5_gram27_run16_eq (run_from_eq row36647Orientation.signs 8 23 0x435153413120537432747254749243825387928686a582a5986482738742854243a885a682a6a3848654827374924372874243a885a682a6a38486547254 box36647_5_gram27_run24_eq (run_from_eq row36647Orientation.signs 8 15 0x435153413120537432747254749243825387928686a582a5986482738742854243a885a682a6a384865482737492 box36647_5_gram27_run32_eq (run_from_eq row36647Orientation.signs 8 7 0x435153413120537432747254749243825387928686a582a5986482738742 box36647_5_gram27_run40_eq (box36647_5_gram27_run48_eq))))))

def box36647_5_gram27 : Tree 11 := .close 55 0x435153413120537432747254749243825387928686a582a5986482738742854243a885a682a6a3848654827374924372874243a885a682a6a38486547254827374924372874285a68654725482737492874285a682a686547254749285a69254725474927495a465426595644251
private theorem box36647_5_gram27_checked : box36647_5_gram27.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram25_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram27_run (by decide +kernel)

def box36647_5_gram25 : Tree 11 := .split 16 0x3210312032103120321092a6216586a46194a96491543120a465a26521659564 4 5 (30814170640721) box36647_5_gram26 box36647_5_gram27
private theorem box36647_5_gram25_checked : box36647_5_gram25.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram24_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram25_run box36647_5_gram25_left_eq box36647_5_gram25_right_eq box36647_5_gram26_checked box36647_5_gram27_checked

private def box36647_5_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram24_right.bind (run row36647Orientation.signs 8 0x32103120321086a4312043a8a46521656154))).map Grid.toRows)
private def box36647_5_gram28_run0 : Option (Grid 11) := box36647_5_gram28_run0Rows.map Grid.ofRows
private theorem box36647_5_gram28_run0_eq : (box36647_5_gram24_right.bind (run row36647Orientation.signs 8 0x32103120321086a4312043a8a46521656154)) = box36647_5_gram28_run0 := by decide +kernel

private def box36647_5_gram28_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram28_run0.bind (run row36647Orientation.signs 1 0x3210))).map Grid.toRows)
private def box36647_5_gram28_run8 : Option (Grid 11) := box36647_5_gram28_run8Rows.map Grid.ofRows
private theorem box36647_5_gram28_run8_eq : (box36647_5_gram28_run0.bind (run row36647Orientation.signs 1 0x3210)) = box36647_5_gram28_run8 := by decide +kernel

private theorem box36647_5_gram28_run : box36647_5_gram24_right.bind (run row36647Orientation.signs 9 0x32103120321086a4312043a8a46521656154) = box36647_5_gram28_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x32103120321086a4312043a8a46521656154 box36647_5_gram28_run0_eq (box36647_5_gram28_run8_eq)

private def box36647_5_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram28_run8 0 0 4 5 (30814170640721) false).map Grid.toRows)
private def box36647_5_gram28_left : Option (Grid 11) := box36647_5_gram28_leftRows.map Grid.ofRows
private theorem box36647_5_gram28_left_eq : splitChild? row36647Orientation.signs box36647_5_gram28_run8 0 0 4 5 (30814170640721) false = box36647_5_gram28_left := by decide +kernel

private def box36647_5_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram28_run8 0 0 4 5 (30814170640721) true).map Grid.toRows)
private def box36647_5_gram28_right : Option (Grid 11) := box36647_5_gram28_rightRows.map Grid.ofRows
private theorem box36647_5_gram28_right_eq : splitChild? row36647Orientation.signs box36647_5_gram28_run8 0 0 4 5 (30814170640721) true = box36647_5_gram28_right := by decide +kernel

private def box36647_5_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram28_left.bind (run row36647Orientation.signs 8 0x85a686544051502185a6819491542154426595644251))).map Grid.toRows)
private def box36647_5_gram29_run0 : Option (Grid 11) := box36647_5_gram29_run0Rows.map Grid.ofRows
private theorem box36647_5_gram29_run0_eq : (box36647_5_gram28_left.bind (run row36647Orientation.signs 8 0x85a686544051502185a6819491542154426595644251)) = box36647_5_gram29_run0 := by decide +kernel

private def box36647_5_gram29_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram29_run0.bind (run row36647Orientation.signs 3 0x85a686544051))).map Grid.toRows)
private def box36647_5_gram29_run8 : Option (Grid 11) := box36647_5_gram29_run8Rows.map Grid.ofRows
private theorem box36647_5_gram29_run8_eq : (box36647_5_gram29_run0.bind (run row36647Orientation.signs 3 0x85a686544051)) = box36647_5_gram29_run8 := by decide +kernel

private theorem box36647_5_gram29_run : box36647_5_gram28_left.bind (run row36647Orientation.signs 11 0x85a686544051502185a6819491542154426595644251) = box36647_5_gram29_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x85a686544051502185a6819491542154426595644251 box36647_5_gram29_run0_eq (box36647_5_gram29_run8_eq)

private def box36647_5_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram29_run8 0 0 5 6 (81885787159368) false).map Grid.toRows)
private def box36647_5_gram29_left : Option (Grid 11) := box36647_5_gram29_leftRows.map Grid.ofRows
private theorem box36647_5_gram29_left_eq : splitChild? row36647Orientation.signs box36647_5_gram29_run8 0 0 5 6 (81885787159368) false = box36647_5_gram29_left := by decide +kernel

private def box36647_5_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram29_run8 0 0 5 6 (81885787159368) true).map Grid.toRows)
private def box36647_5_gram29_right : Option (Grid 11) := box36647_5_gram29_rightRows.map Grid.ofRows
private theorem box36647_5_gram29_right_eq : splitChild? row36647Orientation.signs box36647_5_gram29_run8 0 0 5 6 (81885787159368) true = box36647_5_gram29_right := by decide +kernel

private def box36647_5_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram29_left.bind (run row36647Orientation.signs 8 0x7254724374924382821092a682a68194a984a964865491548054506140518041502185a681a6a465a2654265a16521659564865461546152))).map Grid.toRows)
private def box36647_5_gram30_run0 : Option (Grid 11) := box36647_5_gram30_run0Rows.map Grid.ofRows
private theorem box36647_5_gram30_run0_eq : (box36647_5_gram29_left.bind (run row36647Orientation.signs 8 0x7254724374924382821092a682a68194a984a964865491548054506140518041502185a681a6a465a2654265a16521659564865461546152)) = box36647_5_gram30_run0 := by decide +kernel

private def box36647_5_gram30_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram30_run0.bind (run row36647Orientation.signs 8 0x7254724374924382821092a682a68194a984a964865491548054506140518041502185a681a6a465))).map Grid.toRows)
private def box36647_5_gram30_run8 : Option (Grid 11) := box36647_5_gram30_run8Rows.map Grid.ofRows
private theorem box36647_5_gram30_run8_eq : (box36647_5_gram30_run0.bind (run row36647Orientation.signs 8 0x7254724374924382821092a682a68194a984a964865491548054506140518041502185a681a6a465)) = box36647_5_gram30_run8 := by decide +kernel

private def box36647_5_gram30_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram30_run8.bind (run row36647Orientation.signs 8 0x7254724374924382821092a682a68194a984a96486549154))).map Grid.toRows)
private def box36647_5_gram30_run16 : Option (Grid 11) := box36647_5_gram30_run16Rows.map Grid.ofRows
private theorem box36647_5_gram30_run16_eq : (box36647_5_gram30_run8.bind (run row36647Orientation.signs 8 0x7254724374924382821092a682a68194a984a96486549154)) = box36647_5_gram30_run16 := by decide +kernel

private def box36647_5_gram30_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram30_run16.bind (run row36647Orientation.signs 4 0x7254724374924382))).map Grid.toRows)
private def box36647_5_gram30_run24 : Option (Grid 11) := box36647_5_gram30_run24Rows.map Grid.ofRows
private theorem box36647_5_gram30_run24_eq : (box36647_5_gram30_run16.bind (run row36647Orientation.signs 4 0x7254724374924382)) = box36647_5_gram30_run24 := by decide +kernel

private theorem box36647_5_gram30_run : box36647_5_gram29_left.bind (run row36647Orientation.signs 28 0x7254724374924382821092a682a68194a984a964865491548054506140518041502185a681a6a465a2654265a16521659564865461546152) = box36647_5_gram30_run24 :=
  run_from_eq row36647Orientation.signs 8 20 0x7254724374924382821092a682a68194a984a964865491548054506140518041502185a681a6a465a2654265a16521659564865461546152 box36647_5_gram30_run0_eq (run_from_eq row36647Orientation.signs 8 12 0x7254724374924382821092a682a68194a984a964865491548054506140518041502185a681a6a465 box36647_5_gram30_run8_eq (run_from_eq row36647Orientation.signs 8 4 0x7254724374924382821092a682a68194a984a96486549154 box36647_5_gram30_run16_eq (box36647_5_gram30_run24_eq)))

def box36647_5_gram30 : Tree 11 := .close 28 0x7254724374924382821092a682a68194a984a964865491548054506140518041502185a681a6a465a2654265a16521659564865461546152
private theorem box36647_5_gram30_checked : box36647_5_gram30.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram29_left = true :=
  Tree.checkToFrom_close_eq box36647_5_gram30_run (by decide +kernel)

private def box36647_5_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram29_right.bind (run row36647Orientation.signs 8 0x7254724374924382821092a682a6a9848654805440518041502185a681a6a465a26542652165865461546152))).map Grid.toRows)
private def box36647_5_gram31_run0 : Option (Grid 11) := box36647_5_gram31_run0Rows.map Grid.ofRows
private theorem box36647_5_gram31_run0_eq : (box36647_5_gram29_right.bind (run row36647Orientation.signs 8 0x7254724374924382821092a682a6a9848654805440518041502185a681a6a465a26542652165865461546152)) = box36647_5_gram31_run0 := by decide +kernel

private def box36647_5_gram31_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram31_run0.bind (run row36647Orientation.signs 8 0x7254724374924382821092a682a6a9848654805440518041502185a6))).map Grid.toRows)
private def box36647_5_gram31_run8 : Option (Grid 11) := box36647_5_gram31_run8Rows.map Grid.ofRows
private theorem box36647_5_gram31_run8_eq : (box36647_5_gram31_run0.bind (run row36647Orientation.signs 8 0x7254724374924382821092a682a6a9848654805440518041502185a6)) = box36647_5_gram31_run8 := by decide +kernel

private def box36647_5_gram31_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram31_run8.bind (run row36647Orientation.signs 6 0x7254724374924382821092a6))).map Grid.toRows)
private def box36647_5_gram31_run16 : Option (Grid 11) := box36647_5_gram31_run16Rows.map Grid.ofRows
private theorem box36647_5_gram31_run16_eq : (box36647_5_gram31_run8.bind (run row36647Orientation.signs 6 0x7254724374924382821092a6)) = box36647_5_gram31_run16 := by decide +kernel

private theorem box36647_5_gram31_run : box36647_5_gram29_right.bind (run row36647Orientation.signs 22 0x7254724374924382821092a682a6a9848654805440518041502185a681a6a465a26542652165865461546152) = box36647_5_gram31_run16 :=
  run_from_eq row36647Orientation.signs 8 14 0x7254724374924382821092a682a6a9848654805440518041502185a681a6a465a26542652165865461546152 box36647_5_gram31_run0_eq (run_from_eq row36647Orientation.signs 8 6 0x7254724374924382821092a682a6a9848654805440518041502185a6 box36647_5_gram31_run8_eq (box36647_5_gram31_run16_eq))

def box36647_5_gram31 : Tree 11 := .close 22 0x7254724374924382821092a682a6a9848654805440518041502185a681a6a465a26542652165865461546152
private theorem box36647_5_gram31_checked : box36647_5_gram31.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram29_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram31_run (by decide +kernel)

def box36647_5_gram29 : Tree 11 := .split 11 0x85a686544051502185a6819491542154426595644251 5 6 (81885787159368) box36647_5_gram30 box36647_5_gram31
private theorem box36647_5_gram29_checked : box36647_5_gram29.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram28_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram29_run box36647_5_gram29_left_eq box36647_5_gram29_right_eq box36647_5_gram30_checked box36647_5_gram31_checked

private def box36647_5_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram28_right.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a691544051502195644251))).map Grid.toRows)
private def box36647_5_gram32_run0 : Option (Grid 11) := box36647_5_gram32_run0Rows.map Grid.ofRows
private theorem box36647_5_gram32_run0_eq : (box36647_5_gram28_right.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a691544051502195644251)) = box36647_5_gram32_run0 := by decide +kernel

private def box36647_5_gram32_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram32_run0.bind (run row36647Orientation.signs 2 0x85a68654))).map Grid.toRows)
private def box36647_5_gram32_run8 : Option (Grid 11) := box36647_5_gram32_run8Rows.map Grid.ofRows
private theorem box36647_5_gram32_run8_eq : (box36647_5_gram32_run0.bind (run row36647Orientation.signs 2 0x85a68654)) = box36647_5_gram32_run8 := by decide +kernel

private theorem box36647_5_gram32_run : box36647_5_gram28_right.bind (run row36647Orientation.signs 10 0x85a6865485a6865485a691544051502195644251) = box36647_5_gram32_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x85a6865485a6865485a691544051502195644251 box36647_5_gram32_run0_eq (box36647_5_gram32_run8_eq)

private def box36647_5_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram32_run8 0 0 5 6 (81885787159368) false).map Grid.toRows)
private def box36647_5_gram32_left : Option (Grid 11) := box36647_5_gram32_leftRows.map Grid.ofRows
private theorem box36647_5_gram32_left_eq : splitChild? row36647Orientation.signs box36647_5_gram32_run8 0 0 5 6 (81885787159368) false = box36647_5_gram32_left := by decide +kernel

private def box36647_5_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram32_run8 0 0 5 6 (81885787159368) true).map Grid.toRows)
private def box36647_5_gram32_right : Option (Grid 11) := box36647_5_gram32_rightRows.map Grid.ofRows
private theorem box36647_5_gram32_right_eq : splitChild? row36647Orientation.signs box36647_5_gram32_run8 0 0 5 6 (81885787159368) true = box36647_5_gram32_right := by decide +kernel

private def box36647_5_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram32_left.bind (run row36647Orientation.signs 8 0x407370437492438243724072745170217120821082a686547254715470547083879274929842804185a692a682a6a984a964986486548154a45240524051502185a681a6a2654265a1652165819485649164865461546152))).map Grid.toRows)
private def box36647_5_gram33_run0 : Option (Grid 11) := box36647_5_gram33_run0Rows.map Grid.ofRows
private theorem box36647_5_gram33_run0_eq : (box36647_5_gram32_left.bind (run row36647Orientation.signs 8 0x407370437492438243724072745170217120821082a686547254715470547083879274929842804185a692a682a6a984a964986486548154a45240524051502185a681a6a2654265a1652165819485649164865461546152)) = box36647_5_gram33_run0 := by decide +kernel

private def box36647_5_gram33_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram33_run0.bind (run row36647Orientation.signs 8 0x407370437492438243724072745170217120821082a686547254715470547083879274929842804185a692a682a6a984a964986486548154a45240524051502185a681a6a2654265))).map Grid.toRows)
private def box36647_5_gram33_run8 : Option (Grid 11) := box36647_5_gram33_run8Rows.map Grid.ofRows
private theorem box36647_5_gram33_run8_eq : (box36647_5_gram33_run0.bind (run row36647Orientation.signs 8 0x407370437492438243724072745170217120821082a686547254715470547083879274929842804185a692a682a6a984a964986486548154a45240524051502185a681a6a2654265)) = box36647_5_gram33_run8 := by decide +kernel

private def box36647_5_gram33_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram33_run8.bind (run row36647Orientation.signs 8 0x407370437492438243724072745170217120821082a686547254715470547083879274929842804185a692a682a6a984a964986486548154))).map Grid.toRows)
private def box36647_5_gram33_run16 : Option (Grid 11) := box36647_5_gram33_run16Rows.map Grid.ofRows
private theorem box36647_5_gram33_run16_eq : (box36647_5_gram33_run8.bind (run row36647Orientation.signs 8 0x407370437492438243724072745170217120821082a686547254715470547083879274929842804185a692a682a6a984a964986486548154)) = box36647_5_gram33_run16 := by decide +kernel

private def box36647_5_gram33_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram33_run16.bind (run row36647Orientation.signs 8 0x407370437492438243724072745170217120821082a6865472547154705470838792749298428041))).map Grid.toRows)
private def box36647_5_gram33_run24 : Option (Grid 11) := box36647_5_gram33_run24Rows.map Grid.ofRows
private theorem box36647_5_gram33_run24_eq : (box36647_5_gram33_run16.bind (run row36647Orientation.signs 8 0x407370437492438243724072745170217120821082a6865472547154705470838792749298428041)) = box36647_5_gram33_run24 := by decide +kernel

private def box36647_5_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram33_run24.bind (run row36647Orientation.signs 8 0x407370437492438243724072745170217120821082a68654))).map Grid.toRows)
private def box36647_5_gram33_run32 : Option (Grid 11) := box36647_5_gram33_run32Rows.map Grid.ofRows
private theorem box36647_5_gram33_run32_eq : (box36647_5_gram33_run24.bind (run row36647Orientation.signs 8 0x407370437492438243724072745170217120821082a68654)) = box36647_5_gram33_run32 := by decide +kernel

private def box36647_5_gram33_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram33_run32.bind (run row36647Orientation.signs 4 0x4073704374924382))).map Grid.toRows)
private def box36647_5_gram33_run40 : Option (Grid 11) := box36647_5_gram33_run40Rows.map Grid.ofRows
private theorem box36647_5_gram33_run40_eq : (box36647_5_gram33_run32.bind (run row36647Orientation.signs 4 0x4073704374924382)) = box36647_5_gram33_run40 := by decide +kernel

private theorem box36647_5_gram33_run : box36647_5_gram32_left.bind (run row36647Orientation.signs 44 0x407370437492438243724072745170217120821082a686547254715470547083879274929842804185a692a682a6a984a964986486548154a45240524051502185a681a6a2654265a1652165819485649164865461546152) = box36647_5_gram33_run40 :=
  run_from_eq row36647Orientation.signs 8 36 0x407370437492438243724072745170217120821082a686547254715470547083879274929842804185a692a682a6a984a964986486548154a45240524051502185a681a6a2654265a1652165819485649164865461546152 box36647_5_gram33_run0_eq (run_from_eq row36647Orientation.signs 8 28 0x407370437492438243724072745170217120821082a686547254715470547083879274929842804185a692a682a6a984a964986486548154a45240524051502185a681a6a2654265 box36647_5_gram33_run8_eq (run_from_eq row36647Orientation.signs 8 20 0x407370437492438243724072745170217120821082a686547254715470547083879274929842804185a692a682a6a984a964986486548154 box36647_5_gram33_run16_eq (run_from_eq row36647Orientation.signs 8 12 0x407370437492438243724072745170217120821082a6865472547154705470838792749298428041 box36647_5_gram33_run24_eq (run_from_eq row36647Orientation.signs 8 4 0x407370437492438243724072745170217120821082a68654 box36647_5_gram33_run32_eq (box36647_5_gram33_run40_eq)))))

def box36647_5_gram33 : Tree 11 := .close 44 0x407370437492438243724072745170217120821082a686547254715470547083879274929842804185a692a682a6a984a964986486548154a45240524051502185a681a6a2654265a1652165819485649164865461546152
private theorem box36647_5_gram33_checked : box36647_5_gram33.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram32_left = true :=
  Tree.checkToFrom_close_eq box36647_5_gram33_run (by decide +kernel)

private def box36647_5_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram32_right.bind (run row36647Orientation.signs 8 0x72107254715470547083879274929842821092a682a68194a98498648054a452405240518041502185a681a621a6a2654265a165916461546152))).map Grid.toRows)
private def box36647_5_gram34_run0 : Option (Grid 11) := box36647_5_gram34_run0Rows.map Grid.ofRows
private theorem box36647_5_gram34_run0_eq : (box36647_5_gram32_right.bind (run row36647Orientation.signs 8 0x72107254715470547083879274929842821092a682a68194a98498648054a452405240518041502185a681a621a6a2654265a165916461546152)) = box36647_5_gram34_run0 := by decide +kernel

private def box36647_5_gram34_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram34_run0.bind (run row36647Orientation.signs 8 0x72107254715470547083879274929842821092a682a68194a98498648054a452405240518041502185a6))).map Grid.toRows)
private def box36647_5_gram34_run8 : Option (Grid 11) := box36647_5_gram34_run8Rows.map Grid.ofRows
private theorem box36647_5_gram34_run8_eq : (box36647_5_gram34_run0.bind (run row36647Orientation.signs 8 0x72107254715470547083879274929842821092a682a68194a98498648054a452405240518041502185a6)) = box36647_5_gram34_run8 := by decide +kernel

private def box36647_5_gram34_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram34_run8.bind (run row36647Orientation.signs 8 0x72107254715470547083879274929842821092a682a68194a984))).map Grid.toRows)
private def box36647_5_gram34_run16 : Option (Grid 11) := box36647_5_gram34_run16Rows.map Grid.ofRows
private theorem box36647_5_gram34_run16_eq : (box36647_5_gram34_run8.bind (run row36647Orientation.signs 8 0x72107254715470547083879274929842821092a682a68194a984)) = box36647_5_gram34_run16 := by decide +kernel

private def box36647_5_gram34_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram34_run16.bind (run row36647Orientation.signs 5 0x72107254715470547083))).map Grid.toRows)
private def box36647_5_gram34_run24 : Option (Grid 11) := box36647_5_gram34_run24Rows.map Grid.ofRows
private theorem box36647_5_gram34_run24_eq : (box36647_5_gram34_run16.bind (run row36647Orientation.signs 5 0x72107254715470547083)) = box36647_5_gram34_run24 := by decide +kernel

private theorem box36647_5_gram34_run : box36647_5_gram32_right.bind (run row36647Orientation.signs 29 0x72107254715470547083879274929842821092a682a68194a98498648054a452405240518041502185a681a621a6a2654265a165916461546152) = box36647_5_gram34_run24 :=
  run_from_eq row36647Orientation.signs 8 21 0x72107254715470547083879274929842821092a682a68194a98498648054a452405240518041502185a681a621a6a2654265a165916461546152 box36647_5_gram34_run0_eq (run_from_eq row36647Orientation.signs 8 13 0x72107254715470547083879274929842821092a682a68194a98498648054a452405240518041502185a6 box36647_5_gram34_run8_eq (run_from_eq row36647Orientation.signs 8 5 0x72107254715470547083879274929842821092a682a68194a984 box36647_5_gram34_run16_eq (box36647_5_gram34_run24_eq)))

def box36647_5_gram34 : Tree 11 := .close 29 0x72107254715470547083879274929842821092a682a68194a98498648054a452405240518041502185a681a621a6a2654265a165916461546152
private theorem box36647_5_gram34_checked : box36647_5_gram34.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram32_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram34_run (by decide +kernel)

def box36647_5_gram32 : Tree 11 := .split 10 0x85a6865485a6865485a691544051502195644251 5 6 (81885787159368) box36647_5_gram33 box36647_5_gram34
private theorem box36647_5_gram32_checked : box36647_5_gram32.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram28_right = true :=
  Tree.checkToFrom_split_eq box36647_5_gram32_run box36647_5_gram32_left_eq box36647_5_gram32_right_eq box36647_5_gram33_checked box36647_5_gram34_checked

def box36647_5_gram28 : Tree 11 := .split 9 0x32103120321086a4312043a8a46521656154 4 5 (30814170640721) box36647_5_gram29 box36647_5_gram32
private theorem box36647_5_gram28_checked : box36647_5_gram28.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram24_right = true :=
  Tree.checkToFrom_split_eq box36647_5_gram28_run box36647_5_gram28_left_eq box36647_5_gram28_right_eq box36647_5_gram29_checked box36647_5_gram32_checked

def box36647_5_gram24 : Tree 11 := .split 5 0x6194a45242a6a4968694 5 6 (69117883029706) box36647_5_gram25 box36647_5_gram28
private theorem box36647_5_gram24_checked : box36647_5_gram24.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram23_left = true :=
  Tree.checkToFrom_split_eq box36647_5_gram24_run box36647_5_gram24_left_eq box36647_5_gram24_right_eq box36647_5_gram25_checked box36647_5_gram28_checked

private def box36647_5_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram23_right.bind (run row36647Orientation.signs 8 0x32103120321031203210312021a661949154a45242a698649564))).map Grid.toRows)
private def box36647_5_gram35_run0 : Option (Grid 11) := box36647_5_gram35_run0Rows.map Grid.ofRows
private theorem box36647_5_gram35_run0_eq : (box36647_5_gram23_right.bind (run row36647Orientation.signs 8 0x32103120321031203210312021a661949154a45242a698649564)) = box36647_5_gram35_run0 := by decide +kernel

private def box36647_5_gram35_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram35_run0.bind (run row36647Orientation.signs 5 0x32103120321031203210))).map Grid.toRows)
private def box36647_5_gram35_run8 : Option (Grid 11) := box36647_5_gram35_run8Rows.map Grid.ofRows
private theorem box36647_5_gram35_run8_eq : (box36647_5_gram35_run0.bind (run row36647Orientation.signs 5 0x32103120321031203210)) = box36647_5_gram35_run8 := by decide +kernel

private theorem box36647_5_gram35_run : box36647_5_gram23_right.bind (run row36647Orientation.signs 13 0x32103120321031203210312021a661949154a45242a698649564) = box36647_5_gram35_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x32103120321031203210312021a661949154a45242a698649564 box36647_5_gram35_run0_eq (box36647_5_gram35_run8_eq)

private def box36647_5_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram35_run8 0 0 5 6 (69117883029706) false).map Grid.toRows)
private def box36647_5_gram35_left : Option (Grid 11) := box36647_5_gram35_leftRows.map Grid.ofRows
private theorem box36647_5_gram35_left_eq : splitChild? row36647Orientation.signs box36647_5_gram35_run8 0 0 5 6 (69117883029706) false = box36647_5_gram35_left := by decide +kernel

private def box36647_5_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_5_gram35_run8 0 0 5 6 (69117883029706) true).map Grid.toRows)
private def box36647_5_gram35_right : Option (Grid 11) := box36647_5_gram35_rightRows.map Grid.ofRows
private theorem box36647_5_gram35_right_eq : splitChild? row36647Orientation.signs box36647_5_gram35_run8 0 0 5 6 (69117883029706) true = box36647_5_gram35_right := by decide +kernel

private def box36647_5_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram35_left.bind (run row36647Orientation.signs 8 0xa391a3719371a7617651a73171203120a384327472547154705470837492809293724372874282a99286725482737492874282a943a89286a3847254827374924372874243a8725482737492874282a5725474928561904182a6a9649864925486a14051502186a57495a465a2654265216581949564856491646152))).map Grid.toRows)
private def box36647_5_gram36_run0 : Option (Grid 11) := box36647_5_gram36_run0Rows.map Grid.ofRows
private theorem box36647_5_gram36_run0_eq : (box36647_5_gram35_left.bind (run row36647Orientation.signs 8 0xa391a3719371a7617651a73171203120a384327472547154705470837492809293724372874282a99286725482737492874282a943a89286a3847254827374924372874243a8725482737492874282a5725474928561904182a6a9649864925486a14051502186a57495a465a2654265216581949564856491646152)) = box36647_5_gram36_run0 := by decide +kernel

private def box36647_5_gram36_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram36_run0.bind (run row36647Orientation.signs 8 0xa391a3719371a7617651a73171203120a384327472547154705470837492809293724372874282a99286725482737492874282a943a89286a3847254827374924372874243a8725482737492874282a5725474928561904182a6a9649864925486a14051502186a57495a465))).map Grid.toRows)
private def box36647_5_gram36_run8 : Option (Grid 11) := box36647_5_gram36_run8Rows.map Grid.ofRows
private theorem box36647_5_gram36_run8_eq : (box36647_5_gram36_run0.bind (run row36647Orientation.signs 8 0xa391a3719371a7617651a73171203120a384327472547154705470837492809293724372874282a99286725482737492874282a943a89286a3847254827374924372874243a8725482737492874282a5725474928561904182a6a9649864925486a14051502186a57495a465)) = box36647_5_gram36_run8 := by decide +kernel

private def box36647_5_gram36_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram36_run8.bind (run row36647Orientation.signs 8 0xa391a3719371a7617651a73171203120a384327472547154705470837492809293724372874282a99286725482737492874282a943a89286a3847254827374924372874243a8725482737492874282a5725474928561904182a6a964))).map Grid.toRows)
private def box36647_5_gram36_run16 : Option (Grid 11) := box36647_5_gram36_run16Rows.map Grid.ofRows
private theorem box36647_5_gram36_run16_eq : (box36647_5_gram36_run8.bind (run row36647Orientation.signs 8 0xa391a3719371a7617651a73171203120a384327472547154705470837492809293724372874282a99286725482737492874282a943a89286a3847254827374924372874243a8725482737492874282a5725474928561904182a6a964)) = box36647_5_gram36_run16 := by decide +kernel

private def box36647_5_gram36_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram36_run16.bind (run row36647Orientation.signs 8 0xa391a3719371a7617651a73171203120a384327472547154705470837492809293724372874282a99286725482737492874282a943a89286a3847254827374924372874243a8725482737492))).map Grid.toRows)
private def box36647_5_gram36_run24 : Option (Grid 11) := box36647_5_gram36_run24Rows.map Grid.ofRows
private theorem box36647_5_gram36_run24_eq : (box36647_5_gram36_run16.bind (run row36647Orientation.signs 8 0xa391a3719371a7617651a73171203120a384327472547154705470837492809293724372874282a99286725482737492874282a943a89286a3847254827374924372874243a8725482737492)) = box36647_5_gram36_run24 := by decide +kernel

private def box36647_5_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram36_run24.bind (run row36647Orientation.signs 8 0xa391a3719371a7617651a73171203120a384327472547154705470837492809293724372874282a99286725482737492874282a943a89286a3847254))).map Grid.toRows)
private def box36647_5_gram36_run32 : Option (Grid 11) := box36647_5_gram36_run32Rows.map Grid.ofRows
private theorem box36647_5_gram36_run32_eq : (box36647_5_gram36_run24.bind (run row36647Orientation.signs 8 0xa391a3719371a7617651a73171203120a384327472547154705470837492809293724372874282a99286725482737492874282a943a89286a3847254)) = box36647_5_gram36_run32 := by decide +kernel

private def box36647_5_gram36_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram36_run32.bind (run row36647Orientation.signs 8 0xa391a3719371a7617651a73171203120a384327472547154705470837492809293724372874282a992867254))).map Grid.toRows)
private def box36647_5_gram36_run40 : Option (Grid 11) := box36647_5_gram36_run40Rows.map Grid.ofRows
private theorem box36647_5_gram36_run40_eq : (box36647_5_gram36_run32.bind (run row36647Orientation.signs 8 0xa391a3719371a7617651a73171203120a384327472547154705470837492809293724372874282a992867254)) = box36647_5_gram36_run40 := by decide +kernel

private def box36647_5_gram36_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram36_run40.bind (run row36647Orientation.signs 8 0xa391a3719371a7617651a73171203120a38432747254715470547083))).map Grid.toRows)
private def box36647_5_gram36_run48 : Option (Grid 11) := box36647_5_gram36_run48Rows.map Grid.ofRows
private theorem box36647_5_gram36_run48_eq : (box36647_5_gram36_run40.bind (run row36647Orientation.signs 8 0xa391a3719371a7617651a73171203120a38432747254715470547083)) = box36647_5_gram36_run48 := by decide +kernel

private def box36647_5_gram36_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram36_run48.bind (run row36647Orientation.signs 6 0xa391a3719371a7617651a731))).map Grid.toRows)
private def box36647_5_gram36_run56 : Option (Grid 11) := box36647_5_gram36_run56Rows.map Grid.ofRows
private theorem box36647_5_gram36_run56_eq : (box36647_5_gram36_run48.bind (run row36647Orientation.signs 6 0xa391a3719371a7617651a731)) = box36647_5_gram36_run56 := by decide +kernel

private theorem box36647_5_gram36_run : box36647_5_gram35_left.bind (run row36647Orientation.signs 62 0xa391a3719371a7617651a73171203120a384327472547154705470837492809293724372874282a99286725482737492874282a943a89286a3847254827374924372874243a8725482737492874282a5725474928561904182a6a9649864925486a14051502186a57495a465a2654265216581949564856491646152) = box36647_5_gram36_run56 :=
  run_from_eq row36647Orientation.signs 8 54 0xa391a3719371a7617651a73171203120a384327472547154705470837492809293724372874282a99286725482737492874282a943a89286a3847254827374924372874243a8725482737492874282a5725474928561904182a6a9649864925486a14051502186a57495a465a2654265216581949564856491646152 box36647_5_gram36_run0_eq (run_from_eq row36647Orientation.signs 8 46 0xa391a3719371a7617651a73171203120a384327472547154705470837492809293724372874282a99286725482737492874282a943a89286a3847254827374924372874243a8725482737492874282a5725474928561904182a6a9649864925486a14051502186a57495a465 box36647_5_gram36_run8_eq (run_from_eq row36647Orientation.signs 8 38 0xa391a3719371a7617651a73171203120a384327472547154705470837492809293724372874282a99286725482737492874282a943a89286a3847254827374924372874243a8725482737492874282a5725474928561904182a6a964 box36647_5_gram36_run16_eq (run_from_eq row36647Orientation.signs 8 30 0xa391a3719371a7617651a73171203120a384327472547154705470837492809293724372874282a99286725482737492874282a943a89286a3847254827374924372874243a8725482737492 box36647_5_gram36_run24_eq (run_from_eq row36647Orientation.signs 8 22 0xa391a3719371a7617651a73171203120a384327472547154705470837492809293724372874282a99286725482737492874282a943a89286a3847254 box36647_5_gram36_run32_eq (run_from_eq row36647Orientation.signs 8 14 0xa391a3719371a7617651a73171203120a384327472547154705470837492809293724372874282a992867254 box36647_5_gram36_run40_eq (run_from_eq row36647Orientation.signs 8 6 0xa391a3719371a7617651a73171203120a38432747254715470547083 box36647_5_gram36_run48_eq (box36647_5_gram36_run56_eq)))))))

def box36647_5_gram36 : Tree 11 := .close 62 0xa391a3719371a7617651a73171203120a384327472547154705470837492809293724372874282a99286725482737492874282a943a89286a3847254827374924372874243a8725482737492874282a5725474928561904182a6a9649864925486a14051502186a57495a465a2654265216581949564856491646152
private theorem box36647_5_gram36_checked : box36647_5_gram36.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram35_left = true :=
  Tree.checkToFrom_close_eq box36647_5_gram36_run (by decide +kernel)

private def box36647_5_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram35_right.bind (run row36647Orientation.signs 8 0x503253713271534172317120312043a821a6a38432847254715470838273749243728742821082a681a68065925472547492605286a185615061954185a6869481949864916492546154a4526452605286a195415021a265426521658194916461546152))).map Grid.toRows)
private def box36647_5_gram37_run0 : Option (Grid 11) := box36647_5_gram37_run0Rows.map Grid.ofRows
private theorem box36647_5_gram37_run0_eq : (box36647_5_gram35_right.bind (run row36647Orientation.signs 8 0x503253713271534172317120312043a821a6a38432847254715470838273749243728742821082a681a68065925472547492605286a185615061954185a6869481949864916492546154a4526452605286a195415021a265426521658194916461546152)) = box36647_5_gram37_run0 := by decide +kernel

private def box36647_5_gram37_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram37_run0.bind (run row36647Orientation.signs 8 0x503253713271534172317120312043a821a6a38432847254715470838273749243728742821082a681a68065925472547492605286a185615061954185a6869481949864916492546154a4526452605286a19541))).map Grid.toRows)
private def box36647_5_gram37_run8 : Option (Grid 11) := box36647_5_gram37_run8Rows.map Grid.ofRows
private theorem box36647_5_gram37_run8_eq : (box36647_5_gram37_run0.bind (run row36647Orientation.signs 8 0x503253713271534172317120312043a821a6a38432847254715470838273749243728742821082a681a68065925472547492605286a185615061954185a6869481949864916492546154a4526452605286a19541)) = box36647_5_gram37_run8 := by decide +kernel

private def box36647_5_gram37_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram37_run8.bind (run row36647Orientation.signs 8 0x503253713271534172317120312043a821a6a38432847254715470838273749243728742821082a681a68065925472547492605286a185615061954185a6869481949864))).map Grid.toRows)
private def box36647_5_gram37_run16 : Option (Grid 11) := box36647_5_gram37_run16Rows.map Grid.ofRows
private theorem box36647_5_gram37_run16_eq : (box36647_5_gram37_run8.bind (run row36647Orientation.signs 8 0x503253713271534172317120312043a821a6a38432847254715470838273749243728742821082a681a68065925472547492605286a185615061954185a6869481949864)) = box36647_5_gram37_run16 := by decide +kernel

private def box36647_5_gram37_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram37_run16.bind (run row36647Orientation.signs 8 0x503253713271534172317120312043a821a6a38432847254715470838273749243728742821082a681a680659254725474926052))).map Grid.toRows)
private def box36647_5_gram37_run24 : Option (Grid 11) := box36647_5_gram37_run24Rows.map Grid.ofRows
private theorem box36647_5_gram37_run24_eq : (box36647_5_gram37_run16.bind (run row36647Orientation.signs 8 0x503253713271534172317120312043a821a6a38432847254715470838273749243728742821082a681a680659254725474926052)) = box36647_5_gram37_run24 := by decide +kernel

private def box36647_5_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram37_run24.bind (run row36647Orientation.signs 8 0x503253713271534172317120312043a821a6a38432847254715470838273749243728742))).map Grid.toRows)
private def box36647_5_gram37_run32 : Option (Grid 11) := box36647_5_gram37_run32Rows.map Grid.ofRows
private theorem box36647_5_gram37_run32_eq : (box36647_5_gram37_run24.bind (run row36647Orientation.signs 8 0x503253713271534172317120312043a821a6a38432847254715470838273749243728742)) = box36647_5_gram37_run32 := by decide +kernel

private def box36647_5_gram37_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram37_run32.bind (run row36647Orientation.signs 8 0x503253713271534172317120312043a821a6a384))).map Grid.toRows)
private def box36647_5_gram37_run40 : Option (Grid 11) := box36647_5_gram37_run40Rows.map Grid.ofRows
private theorem box36647_5_gram37_run40_eq : (box36647_5_gram37_run32.bind (run row36647Orientation.signs 8 0x503253713271534172317120312043a821a6a384)) = box36647_5_gram37_run40 := by decide +kernel

private def box36647_5_gram37_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_5_gram37_run40.bind (run row36647Orientation.signs 2 0x50325371))).map Grid.toRows)
private def box36647_5_gram37_run48 : Option (Grid 11) := box36647_5_gram37_run48Rows.map Grid.ofRows
private theorem box36647_5_gram37_run48_eq : (box36647_5_gram37_run40.bind (run row36647Orientation.signs 2 0x50325371)) = box36647_5_gram37_run48 := by decide +kernel

private theorem box36647_5_gram37_run : box36647_5_gram35_right.bind (run row36647Orientation.signs 50 0x503253713271534172317120312043a821a6a38432847254715470838273749243728742821082a681a68065925472547492605286a185615061954185a6869481949864916492546154a4526452605286a195415021a265426521658194916461546152) = box36647_5_gram37_run48 :=
  run_from_eq row36647Orientation.signs 8 42 0x503253713271534172317120312043a821a6a38432847254715470838273749243728742821082a681a68065925472547492605286a185615061954185a6869481949864916492546154a4526452605286a195415021a265426521658194916461546152 box36647_5_gram37_run0_eq (run_from_eq row36647Orientation.signs 8 34 0x503253713271534172317120312043a821a6a38432847254715470838273749243728742821082a681a68065925472547492605286a185615061954185a6869481949864916492546154a4526452605286a19541 box36647_5_gram37_run8_eq (run_from_eq row36647Orientation.signs 8 26 0x503253713271534172317120312043a821a6a38432847254715470838273749243728742821082a681a68065925472547492605286a185615061954185a6869481949864 box36647_5_gram37_run16_eq (run_from_eq row36647Orientation.signs 8 18 0x503253713271534172317120312043a821a6a38432847254715470838273749243728742821082a681a680659254725474926052 box36647_5_gram37_run24_eq (run_from_eq row36647Orientation.signs 8 10 0x503253713271534172317120312043a821a6a38432847254715470838273749243728742 box36647_5_gram37_run32_eq (run_from_eq row36647Orientation.signs 8 2 0x503253713271534172317120312043a821a6a384 box36647_5_gram37_run40_eq (box36647_5_gram37_run48_eq))))))

def box36647_5_gram37 : Tree 11 := .close 50 0x503253713271534172317120312043a821a6a38432847254715470838273749243728742821082a681a68065925472547492605286a185615061954185a6869481949864916492546154a4526452605286a195415021a265426521658194916461546152
private theorem box36647_5_gram37_checked : box36647_5_gram37.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram35_right = true :=
  Tree.checkToFrom_close_eq box36647_5_gram37_run (by decide +kernel)

def box36647_5_gram35 : Tree 11 := .split 13 0x32103120321031203210312021a661949154a45242a698649564 5 6 (69117883029706) box36647_5_gram36 box36647_5_gram37
private theorem box36647_5_gram35_checked : box36647_5_gram35.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram23_right = true :=
  Tree.checkToFrom_split_eq box36647_5_gram35_run box36647_5_gram35_left_eq box36647_5_gram35_right_eq box36647_5_gram36_checked box36647_5_gram37_checked

def box36647_5_gram23 : Tree 11 := .split 1 0x4251 4 6 (-171261116067001) box36647_5_gram24 box36647_5_gram35
private theorem box36647_5_gram23_checked : box36647_5_gram23.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram13_right = true :=
  Tree.checkToFrom_split_eq box36647_5_gram23_run box36647_5_gram23_left_eq box36647_5_gram23_right_eq box36647_5_gram24_checked box36647_5_gram35_checked

def box36647_5_gram13 : Tree 11 := .split 3 0x21a6a2656152 4 5 (18046266511059) box36647_5_gram14 box36647_5_gram23
theorem box36647_5_gram13_checked : box36647_5_gram13.checkToFrom row36647Orientation.signs (fun _ => false) box36647_5_gram5_right = true :=
  Tree.checkToFrom_split_eq box36647_5_gram13_run box36647_5_gram13_left_eq box36647_5_gram13_right_eq box36647_5_gram14_checked box36647_5_gram23_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
