module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30493Box08.Bounds

/-! # Gram checks for row 30493 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30493_8_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram0_right.bind (run row30493Orientation.signs 6 0xb26321539832b36121303120))).map Grid.toRows)
private def box30493_8_gram150_run0 : Option (Grid 12) := box30493_8_gram150_run0Rows.map Grid.ofRows
private theorem box30493_8_gram150_run0_eq : (box30493_8_gram0_right.bind (run row30493Orientation.signs 6 0xb26321539832b36121303120)) = box30493_8_gram150_run0 := by decide +kernel

private theorem box30493_8_gram150_run : box30493_8_gram0_right.bind (run row30493Orientation.signs 6 0xb26321539832b36121303120) = box30493_8_gram150_run0 :=
  box30493_8_gram150_run0_eq

private def box30493_8_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram150_run0 0 0 3 5 (-81307731283696) false).map Grid.toRows)
private def box30493_8_gram150_left : Option (Grid 12) := box30493_8_gram150_leftRows.map Grid.ofRows
private theorem box30493_8_gram150_left_eq : splitChild? row30493Orientation.signs box30493_8_gram150_run0 0 0 3 5 (-81307731283696) false = box30493_8_gram150_left := by decide +kernel

private def box30493_8_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram150_run0 0 0 3 5 (-81307731283696) true).map Grid.toRows)
private def box30493_8_gram150_right : Option (Grid 12) := box30493_8_gram150_rightRows.map Grid.ofRows
private theorem box30493_8_gram150_right_eq : splitChild? row30493Orientation.signs box30493_8_gram150_run0 0 0 3 5 (-81307731283696) true = box30493_8_gram150_right := by decide +kernel

private def box30493_8_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram150_left.bind (run row30493Orientation.signs 32 0x653263b1b371b1607120312071b6b0753265b1a4b054a1b3b163607275625362635270325032a3417631b450b596b975b375b0753265a1848193b0639853b1538492439275625362635291327032503295715061973176315431923140317120312043104210326543927192b372536263526152913270323251923142314031532131205496326591652153536263529532))).map Grid.toRows)
private def box30493_8_gram151_run0 : Option (Grid 12) := box30493_8_gram151_run0Rows.map Grid.ofRows
private theorem box30493_8_gram151_run0_eq : (box30493_8_gram150_left.bind (run row30493Orientation.signs 32 0x653263b1b371b1607120312071b6b0753265b1a4b054a1b3b163607275625362635270325032a3417631b450b596b975b375b0753265a1848193b0639853b1538492439275625362635291327032503295715061973176315431923140317120312043104210326543927192b372536263526152913270323251923142314031532131205496326591652153536263529532)) = box30493_8_gram151_run0 := by decide +kernel

private def box30493_8_gram151_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram151_run0.bind (run row30493Orientation.signs 32 0x653263b1b371b1607120312071b6b0753265b1a4b054a1b3b163607275625362635270325032a3417631b450b596b975b375b0753265a1848193b0639853b153849243927562536263529132703250329571))).map Grid.toRows)
private def box30493_8_gram151_run32 : Option (Grid 12) := box30493_8_gram151_run32Rows.map Grid.ofRows
private theorem box30493_8_gram151_run32_eq : (box30493_8_gram151_run0.bind (run row30493Orientation.signs 32 0x653263b1b371b1607120312071b6b0753265b1a4b054a1b3b163607275625362635270325032a3417631b450b596b975b375b0753265a1848193b0639853b153849243927562536263529132703250329571)) = box30493_8_gram151_run32 := by decide +kernel

private def box30493_8_gram151_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram151_run32.bind (run row30493Orientation.signs 9 0x653263b1b371b1607120312071b6b0753265))).map Grid.toRows)
private def box30493_8_gram151_run64 : Option (Grid 12) := box30493_8_gram151_run64Rows.map Grid.ofRows
private theorem box30493_8_gram151_run64_eq : (box30493_8_gram151_run32.bind (run row30493Orientation.signs 9 0x653263b1b371b1607120312071b6b0753265)) = box30493_8_gram151_run64 := by decide +kernel

private theorem box30493_8_gram151_run : box30493_8_gram150_left.bind (run row30493Orientation.signs 73 0x653263b1b371b1607120312071b6b0753265b1a4b054a1b3b163607275625362635270325032a3417631b450b596b975b375b0753265a1848193b0639853b1538492439275625362635291327032503295715061973176315431923140317120312043104210326543927192b372536263526152913270323251923142314031532131205496326591652153536263529532) = box30493_8_gram151_run64 :=
  run_from_eq row30493Orientation.signs 32 41 0x653263b1b371b1607120312071b6b0753265b1a4b054a1b3b163607275625362635270325032a3417631b450b596b975b375b0753265a1848193b0639853b1538492439275625362635291327032503295715061973176315431923140317120312043104210326543927192b372536263526152913270323251923142314031532131205496326591652153536263529532 box30493_8_gram151_run0_eq (run_from_eq row30493Orientation.signs 32 9 0x653263b1b371b1607120312071b6b0753265b1a4b054a1b3b163607275625362635270325032a3417631b450b596b975b375b0753265a1848193b0639853b153849243927562536263529132703250329571 box30493_8_gram151_run32_eq (box30493_8_gram151_run64_eq))

def box30493_8_gram151 : Tree 12 := .close 73 0x653263b1b371b1607120312071b6b0753265b1a4b054a1b3b163607275625362635270325032a3417631b450b596b975b375b0753265a1848193b0639853b1538492439275625362635291327032503295715061973176315431923140317120312043104210326543927192b372536263526152913270323251923142314031532131205496326591652153536263529532
private theorem box30493_8_gram151_checked : box30493_8_gram151.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram150_left = true :=
  Tree.checkToFrom_close_eq box30493_8_gram151_run (by decide +kernel)

private def box30493_8_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram150_right.bind (run row30493Orientation.signs 3 0x403131203265))).map Grid.toRows)
private def box30493_8_gram152_run0 : Option (Grid 12) := box30493_8_gram152_run0Rows.map Grid.ofRows
private theorem box30493_8_gram152_run0_eq : (box30493_8_gram150_right.bind (run row30493Orientation.signs 3 0x403131203265)) = box30493_8_gram152_run0 := by decide +kernel

private theorem box30493_8_gram152_run : box30493_8_gram150_right.bind (run row30493Orientation.signs 3 0x403131203265) = box30493_8_gram152_run0 :=
  box30493_8_gram152_run0_eq

private def box30493_8_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram152_run0 0 0 3 5 (-51769382840894) false).map Grid.toRows)
private def box30493_8_gram152_left : Option (Grid 12) := box30493_8_gram152_leftRows.map Grid.ofRows
private theorem box30493_8_gram152_left_eq : splitChild? row30493Orientation.signs box30493_8_gram152_run0 0 0 3 5 (-51769382840894) false = box30493_8_gram152_left := by decide +kernel

private def box30493_8_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram152_run0 0 0 3 5 (-51769382840894) true).map Grid.toRows)
private def box30493_8_gram152_right : Option (Grid 12) := box30493_8_gram152_rightRows.map Grid.ofRows
private theorem box30493_8_gram152_right_eq : splitChild? row30493Orientation.signs box30493_8_gram152_run0 0 0 3 5 (-51769382840894) true = box30493_8_gram152_right := by decide +kernel

private def box30493_8_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram152_left.bind (run row30493Orientation.signs 6 0x31204210b375326571532153))).map Grid.toRows)
private def box30493_8_gram153_run0 : Option (Grid 12) := box30493_8_gram153_run0Rows.map Grid.ofRows
private theorem box30493_8_gram153_run0_eq : (box30493_8_gram152_left.bind (run row30493Orientation.signs 6 0x31204210b375326571532153)) = box30493_8_gram153_run0 := by decide +kernel

private theorem box30493_8_gram153_run : box30493_8_gram152_left.bind (run row30493Orientation.signs 6 0x31204210b375326571532153) = box30493_8_gram153_run0 :=
  box30493_8_gram153_run0_eq

private def box30493_8_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram153_run0 0 0 2 3 (131956563854981) false).map Grid.toRows)
private def box30493_8_gram153_left : Option (Grid 12) := box30493_8_gram153_leftRows.map Grid.ofRows
private theorem box30493_8_gram153_left_eq : splitChild? row30493Orientation.signs box30493_8_gram153_run0 0 0 2 3 (131956563854981) false = box30493_8_gram153_left := by decide +kernel

private def box30493_8_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram153_run0 0 0 2 3 (131956563854981) true).map Grid.toRows)
private def box30493_8_gram153_right : Option (Grid 12) := box30493_8_gram153_rightRows.map Grid.ofRows
private theorem box30493_8_gram153_right_eq : splitChild? row30493Orientation.signs box30493_8_gram153_run0 0 0 2 3 (131956563854981) true = box30493_8_gram153_right := by decide +kernel

private def box30493_8_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram153_left.bind (run row30493Orientation.signs 3 0x7120b0727032))).map Grid.toRows)
private def box30493_8_gram154_run0 : Option (Grid 12) := box30493_8_gram154_run0Rows.map Grid.ofRows
private theorem box30493_8_gram154_run0_eq : (box30493_8_gram153_left.bind (run row30493Orientation.signs 3 0x7120b0727032)) = box30493_8_gram154_run0 := by decide +kernel

private theorem box30493_8_gram154_run : box30493_8_gram153_left.bind (run row30493Orientation.signs 3 0x7120b0727032) = box30493_8_gram154_run0 :=
  box30493_8_gram154_run0_eq

private def box30493_8_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram154_run0 0 0 3 5 (-66538557062295) false).map Grid.toRows)
private def box30493_8_gram154_left : Option (Grid 12) := box30493_8_gram154_leftRows.map Grid.ofRows
private theorem box30493_8_gram154_left_eq : splitChild? row30493Orientation.signs box30493_8_gram154_run0 0 0 3 5 (-66538557062295) false = box30493_8_gram154_left := by decide +kernel

private def box30493_8_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram154_run0 0 0 3 5 (-66538557062295) true).map Grid.toRows)
private def box30493_8_gram154_right : Option (Grid 12) := box30493_8_gram154_rightRows.map Grid.ofRows
private theorem box30493_8_gram154_right_eq : splitChild? row30493Orientation.signs box30493_8_gram154_run0 0 0 3 5 (-66538557062295) true = box30493_8_gram154_right := by decide +kernel

private def box30493_8_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram154_left.bind (run row30493Orientation.signs 29 0xb47574507493543143105497b3757493978398538753815361537492439287627562957176314231403131208163865371532153635295325032))).map Grid.toRows)
private def box30493_8_gram155_run0 : Option (Grid 12) := box30493_8_gram155_run0Rows.map Grid.ofRows
private theorem box30493_8_gram155_run0_eq : (box30493_8_gram154_left.bind (run row30493Orientation.signs 29 0xb47574507493543143105497b3757493978398538753815361537492439287627562957176314231403131208163865371532153635295325032)) = box30493_8_gram155_run0 := by decide +kernel

private theorem box30493_8_gram155_run : box30493_8_gram154_left.bind (run row30493Orientation.signs 29 0xb47574507493543143105497b3757493978398538753815361537492439287627562957176314231403131208163865371532153635295325032) = box30493_8_gram155_run0 :=
  box30493_8_gram155_run0_eq

private def box30493_8_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram155_run0 0 0 2 3 (123314242102240) false).map Grid.toRows)
private def box30493_8_gram155_left : Option (Grid 12) := box30493_8_gram155_leftRows.map Grid.ofRows
private theorem box30493_8_gram155_left_eq : splitChild? row30493Orientation.signs box30493_8_gram155_run0 0 0 2 3 (123314242102240) false = box30493_8_gram155_left := by decide +kernel

private def box30493_8_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram155_run0 0 0 2 3 (123314242102240) true).map Grid.toRows)
private def box30493_8_gram155_right : Option (Grid 12) := box30493_8_gram155_rightRows.map Grid.ofRows
private theorem box30493_8_gram155_right_eq : splitChild? row30493Orientation.signs box30493_8_gram155_run0 0 0 2 3 (123314242102240) true = box30493_8_gram155_right := by decide +kernel

private def box30493_8_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram155_left.bind (run row30493Orientation.signs 32 0x821081baa1b771b5b1a4a783a3b1b860b160b410a1b7b075b1a4a1b3a783b163b8538753756276b1a3b1b061a341b375b1a4a1b3756276b1a3418720b410b1a4a1b34392a3414031b410b1a4a1b342534392a341b475b1a4a1848073b16342538492749243924210b475b375b0758273506387534253749243926072756276325431403174507120b063506386534253439260726352763270325032))).map Grid.toRows)
private def box30493_8_gram156_run0 : Option (Grid 12) := box30493_8_gram156_run0Rows.map Grid.ofRows
private theorem box30493_8_gram156_run0_eq : (box30493_8_gram155_left.bind (run row30493Orientation.signs 32 0x821081baa1b771b5b1a4a783a3b1b860b160b410a1b7b075b1a4a1b3a783b163b8538753756276b1a3b1b061a341b375b1a4a1b3756276b1a3418720b410b1a4a1b34392a3414031b410b1a4a1b342534392a341b475b1a4a1848073b16342538492749243924210b475b375b0758273506387534253749243926072756276325431403174507120b063506386534253439260726352763270325032)) = box30493_8_gram156_run0 := by decide +kernel

private def box30493_8_gram156_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram156_run0.bind (run row30493Orientation.signs 32 0x821081baa1b771b5b1a4a783a3b1b860b160b410a1b7b075b1a4a1b3a783b163b8538753756276b1a3b1b061a341b375b1a4a1b3756276b1a3418720b410b1a4a1b34392a3414031b410b1a4a1b342534392a341b475b1a4a1848073))).map Grid.toRows)
private def box30493_8_gram156_run32 : Option (Grid 12) := box30493_8_gram156_run32Rows.map Grid.ofRows
private theorem box30493_8_gram156_run32_eq : (box30493_8_gram156_run0.bind (run row30493Orientation.signs 32 0x821081baa1b771b5b1a4a783a3b1b860b160b410a1b7b075b1a4a1b3a783b163b8538753756276b1a3b1b061a341b375b1a4a1b3756276b1a3418720b410b1a4a1b34392a3414031b410b1a4a1b342534392a341b475b1a4a1848073)) = box30493_8_gram156_run32 := by decide +kernel

private def box30493_8_gram156_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram156_run32.bind (run row30493Orientation.signs 14 0x821081baa1b771b5b1a4a783a3b1b860b160b410a1b7b075b1a4a1b3))).map Grid.toRows)
private def box30493_8_gram156_run64 : Option (Grid 12) := box30493_8_gram156_run64Rows.map Grid.ofRows
private theorem box30493_8_gram156_run64_eq : (box30493_8_gram156_run32.bind (run row30493Orientation.signs 14 0x821081baa1b771b5b1a4a783a3b1b860b160b410a1b7b075b1a4a1b3)) = box30493_8_gram156_run64 := by decide +kernel

private theorem box30493_8_gram156_run : box30493_8_gram155_left.bind (run row30493Orientation.signs 78 0x821081baa1b771b5b1a4a783a3b1b860b160b410a1b7b075b1a4a1b3a783b163b8538753756276b1a3b1b061a341b375b1a4a1b3756276b1a3418720b410b1a4a1b34392a3414031b410b1a4a1b342534392a341b475b1a4a1848073b16342538492749243924210b475b375b0758273506387534253749243926072756276325431403174507120b063506386534253439260726352763270325032) = box30493_8_gram156_run64 :=
  run_from_eq row30493Orientation.signs 32 46 0x821081baa1b771b5b1a4a783a3b1b860b160b410a1b7b075b1a4a1b3a783b163b8538753756276b1a3b1b061a341b375b1a4a1b3756276b1a3418720b410b1a4a1b34392a3414031b410b1a4a1b342534392a341b475b1a4a1848073b16342538492749243924210b475b375b0758273506387534253749243926072756276325431403174507120b063506386534253439260726352763270325032 box30493_8_gram156_run0_eq (run_from_eq row30493Orientation.signs 32 14 0x821081baa1b771b5b1a4a783a3b1b860b160b410a1b7b075b1a4a1b3a783b163b8538753756276b1a3b1b061a341b375b1a4a1b3756276b1a3418720b410b1a4a1b34392a3414031b410b1a4a1b342534392a341b475b1a4a1848073 box30493_8_gram156_run32_eq (box30493_8_gram156_run64_eq))

def box30493_8_gram156 : Tree 12 := .close 78 0x821081baa1b771b5b1a4a783a3b1b860b160b410a1b7b075b1a4a1b3a783b163b8538753756276b1a3b1b061a341b375b1a4a1b3756276b1a3418720b410b1a4a1b34392a3414031b410b1a4a1b342534392a341b475b1a4a1848073b16342538492749243924210b475b375b0758273506387534253749243926072756276325431403174507120b063506386534253439260726352763270325032
private theorem box30493_8_gram156_checked : box30493_8_gram156.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram155_left = true :=
  Tree.checkToFrom_close_eq box30493_8_gram156_run (by decide +kernel)

private def box30493_8_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram155_right.bind (run row30493Orientation.signs 30 0xb1a4a1b3b1636153b371a34171203120b410b075b1a4a184b563b163b063815361532153849250727562635298327632703250327631213031204210))).map Grid.toRows)
private def box30493_8_gram157_run0 : Option (Grid 12) := box30493_8_gram157_run0Rows.map Grid.ofRows
private theorem box30493_8_gram157_run0_eq : (box30493_8_gram155_right.bind (run row30493Orientation.signs 30 0xb1a4a1b3b1636153b371a34171203120b410b075b1a4a184b563b163b063815361532153849250727562635298327632703250327631213031204210)) = box30493_8_gram157_run0 := by decide +kernel

private theorem box30493_8_gram157_run : box30493_8_gram155_right.bind (run row30493Orientation.signs 30 0xb1a4a1b3b1636153b371a34171203120b410b075b1a4a184b563b163b063815361532153849250727562635298327632703250327631213031204210) = box30493_8_gram157_run0 :=
  box30493_8_gram157_run0_eq

def box30493_8_gram157 : Tree 12 := .close 30 0xb1a4a1b3b1636153b371a34171203120b410b075b1a4a184b563b163b063815361532153849250727562635298327632703250327631213031204210
private theorem box30493_8_gram157_checked : box30493_8_gram157.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram155_right = true :=
  Tree.checkToFrom_close_eq box30493_8_gram157_run (by decide +kernel)

def box30493_8_gram155 : Tree 12 := .split 29 0xb47574507493543143105497b3757493978398538753815361537492439287627562957176314231403131208163865371532153635295325032 2 3 (123314242102240) box30493_8_gram156 box30493_8_gram157
private theorem box30493_8_gram155_checked : box30493_8_gram155.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram154_left = true :=
  Tree.checkToFrom_split_eq box30493_8_gram155_run box30493_8_gram155_left_eq box30493_8_gram155_right_eq box30493_8_gram156_checked box30493_8_gram157_checked

private def box30493_8_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram154_right.bind (run row30493Orientation.signs 7 0x5481815384928163865342536352))).map Grid.toRows)
private def box30493_8_gram158_run0 : Option (Grid 12) := box30493_8_gram158_run0Rows.map Grid.ofRows
private theorem box30493_8_gram158_run0_eq : (box30493_8_gram154_right.bind (run row30493Orientation.signs 7 0x5481815384928163865342536352)) = box30493_8_gram158_run0 := by decide +kernel

private theorem box30493_8_gram158_run : box30493_8_gram154_right.bind (run row30493Orientation.signs 7 0x5481815384928163865342536352) = box30493_8_gram158_run0 :=
  box30493_8_gram158_run0_eq

private def box30493_8_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram158_run0 0 0 2 3 (123314242102240) false).map Grid.toRows)
private def box30493_8_gram158_left : Option (Grid 12) := box30493_8_gram158_leftRows.map Grid.ofRows
private theorem box30493_8_gram158_left_eq : splitChild? row30493Orientation.signs box30493_8_gram158_run0 0 0 2 3 (123314242102240) false = box30493_8_gram158_left := by decide +kernel

private def box30493_8_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram158_run0 0 0 2 3 (123314242102240) true).map Grid.toRows)
private def box30493_8_gram158_right : Option (Grid 12) := box30493_8_gram158_rightRows.map Grid.ofRows
private theorem box30493_8_gram158_right_eq : splitChild? row30493Orientation.signs box30493_8_gram158_run0 0 0 2 3 (123314242102240) true = box30493_8_gram158_right := by decide +kernel

private def box30493_8_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram158_left.bind (run row30493Orientation.signs 32 0x31b6b3756175b1a4756276b17631b5317160b410a1b771b540b5b375b075b1a4a1b3756276b1b061b531b410b1a4a7b3a1b3b4315431b1a4a18484924382b431b48082738073875384924382b45071204210a3b887b3b853b153405140313120b375b07582655073865376536153215363526052753270325032))).map Grid.toRows)
private def box30493_8_gram159_run0 : Option (Grid 12) := box30493_8_gram159_run0Rows.map Grid.ofRows
private theorem box30493_8_gram159_run0_eq : (box30493_8_gram158_left.bind (run row30493Orientation.signs 32 0x31b6b3756175b1a4756276b17631b5317160b410a1b771b540b5b375b075b1a4a1b3756276b1b061b531b410b1a4a7b3a1b3b4315431b1a4a18484924382b431b48082738073875384924382b45071204210a3b887b3b853b153405140313120b375b07582655073865376536153215363526052753270325032)) = box30493_8_gram159_run0 := by decide +kernel

private def box30493_8_gram159_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram159_run0.bind (run row30493Orientation.signs 29 0x31b6b3756175b1a4756276b17631b5317160b410a1b771b540b5b375b075b1a4a1b3756276b1b061b531b410b1a4a7b3a1b3b4315431b1a4a184))).map Grid.toRows)
private def box30493_8_gram159_run32 : Option (Grid 12) := box30493_8_gram159_run32Rows.map Grid.ofRows
private theorem box30493_8_gram159_run32_eq : (box30493_8_gram159_run0.bind (run row30493Orientation.signs 29 0x31b6b3756175b1a4756276b17631b5317160b410a1b771b540b5b375b075b1a4a1b3756276b1b061b531b410b1a4a7b3a1b3b4315431b1a4a184)) = box30493_8_gram159_run32 := by decide +kernel

private theorem box30493_8_gram159_run : box30493_8_gram158_left.bind (run row30493Orientation.signs 61 0x31b6b3756175b1a4756276b17631b5317160b410a1b771b540b5b375b075b1a4a1b3756276b1b061b531b410b1a4a7b3a1b3b4315431b1a4a18484924382b431b48082738073875384924382b45071204210a3b887b3b853b153405140313120b375b07582655073865376536153215363526052753270325032) = box30493_8_gram159_run32 :=
  run_from_eq row30493Orientation.signs 32 29 0x31b6b3756175b1a4756276b17631b5317160b410a1b771b540b5b375b075b1a4a1b3756276b1b061b531b410b1a4a7b3a1b3b4315431b1a4a18484924382b431b48082738073875384924382b45071204210a3b887b3b853b153405140313120b375b07582655073865376536153215363526052753270325032 box30493_8_gram159_run0_eq (box30493_8_gram159_run32_eq)

def box30493_8_gram159 : Tree 12 := .close 61 0x31b6b3756175b1a4756276b17631b5317160b410a1b771b540b5b375b075b1a4a1b3756276b1b061b531b410b1a4a7b3a1b3b4315431b1a4a18484924382b431b48082738073875384924382b45071204210a3b887b3b853b153405140313120b375b07582655073865376536153215363526052753270325032
private theorem box30493_8_gram159_checked : box30493_8_gram159.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram158_left = true :=
  Tree.checkToFrom_close_eq box30493_8_gram159_run (by decide +kernel)

private def box30493_8_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram158_right.bind (run row30493Orientation.signs 32 0xb371b36161b0716071b6b075b1a4a1b3b1637653756276b1b061a341b410b375b075b1a4a184b1637653b45381536153849243924382756260527631543140317120312043104210b37582655073b0638653425371536153215363529832763275327032403121303120))).map Grid.toRows)
private def box30493_8_gram160_run0 : Option (Grid 12) := box30493_8_gram160_run0Rows.map Grid.ofRows
private theorem box30493_8_gram160_run0_eq : (box30493_8_gram158_right.bind (run row30493Orientation.signs 32 0xb371b36161b0716071b6b075b1a4a1b3b1637653756276b1b061a341b410b375b075b1a4a184b1637653b45381536153849243924382756260527631543140317120312043104210b37582655073b0638653425371536153215363529832763275327032403121303120)) = box30493_8_gram160_run0 := by decide +kernel

private def box30493_8_gram160_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram160_run0.bind (run row30493Orientation.signs 21 0xb371b36161b0716071b6b075b1a4a1b3b1637653756276b1b061a341b410b375b075b1a4a184b1637653))).map Grid.toRows)
private def box30493_8_gram160_run32 : Option (Grid 12) := box30493_8_gram160_run32Rows.map Grid.ofRows
private theorem box30493_8_gram160_run32_eq : (box30493_8_gram160_run0.bind (run row30493Orientation.signs 21 0xb371b36161b0716071b6b075b1a4a1b3b1637653756276b1b061a341b410b375b075b1a4a184b1637653)) = box30493_8_gram160_run32 := by decide +kernel

private theorem box30493_8_gram160_run : box30493_8_gram158_right.bind (run row30493Orientation.signs 53 0xb371b36161b0716071b6b075b1a4a1b3b1637653756276b1b061a341b410b375b075b1a4a184b1637653b45381536153849243924382756260527631543140317120312043104210b37582655073b0638653425371536153215363529832763275327032403121303120) = box30493_8_gram160_run32 :=
  run_from_eq row30493Orientation.signs 32 21 0xb371b36161b0716071b6b075b1a4a1b3b1637653756276b1b061a341b410b375b075b1a4a184b1637653b45381536153849243924382756260527631543140317120312043104210b37582655073b0638653425371536153215363529832763275327032403121303120 box30493_8_gram160_run0_eq (box30493_8_gram160_run32_eq)

def box30493_8_gram160 : Tree 12 := .close 53 0xb371b36161b0716071b6b075b1a4a1b3b1637653756276b1b061a341b410b375b075b1a4a184b1637653b45381536153849243924382756260527631543140317120312043104210b37582655073b0638653425371536153215363529832763275327032403121303120
private theorem box30493_8_gram160_checked : box30493_8_gram160.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram158_right = true :=
  Tree.checkToFrom_close_eq box30493_8_gram160_run (by decide +kernel)

def box30493_8_gram158 : Tree 12 := .split 7 0x5481815384928163865342536352 2 3 (123314242102240) box30493_8_gram159 box30493_8_gram160
private theorem box30493_8_gram158_checked : box30493_8_gram158.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram154_right = true :=
  Tree.checkToFrom_split_eq box30493_8_gram158_run box30493_8_gram158_left_eq box30493_8_gram158_right_eq box30493_8_gram159_checked box30493_8_gram160_checked

def box30493_8_gram154 : Tree 12 := .split 3 0x7120b0727032 3 5 (-66538557062295) box30493_8_gram155 box30493_8_gram158
private theorem box30493_8_gram154_checked : box30493_8_gram154.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram153_left = true :=
  Tree.checkToFrom_split_eq box30493_8_gram154_run box30493_8_gram154_left_eq box30493_8_gram154_right_eq box30493_8_gram155_checked box30493_8_gram158_checked

private def box30493_8_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram153_right.bind (run row30493Orientation.signs 32 0x723171302130321071b631b6b375b1a4b563756276b17631b4314310b375b1a4a184b163b4538153615384924382756276315431712031204310421082655493819386536153215343926352983286329532913270324231403121303120))).map Grid.toRows)
private def box30493_8_gram161_run0 : Option (Grid 12) := box30493_8_gram161_run0Rows.map Grid.ofRows
private theorem box30493_8_gram161_run0_eq : (box30493_8_gram153_right.bind (run row30493Orientation.signs 32 0x723171302130321071b631b6b375b1a4b563756276b17631b4314310b375b1a4a184b163b4538153615384924382756276315431712031204310421082655493819386536153215343926352983286329532913270324231403121303120)) = box30493_8_gram161_run0 := by decide +kernel

private def box30493_8_gram161_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram161_run0.bind (run row30493Orientation.signs 15 0x723171302130321071b631b6b375b1a4b563756276b17631b4314310b375))).map Grid.toRows)
private def box30493_8_gram161_run32 : Option (Grid 12) := box30493_8_gram161_run32Rows.map Grid.ofRows
private theorem box30493_8_gram161_run32_eq : (box30493_8_gram161_run0.bind (run row30493Orientation.signs 15 0x723171302130321071b631b6b375b1a4b563756276b17631b4314310b375)) = box30493_8_gram161_run32 := by decide +kernel

private theorem box30493_8_gram161_run : box30493_8_gram153_right.bind (run row30493Orientation.signs 47 0x723171302130321071b631b6b375b1a4b563756276b17631b4314310b375b1a4a184b163b4538153615384924382756276315431712031204310421082655493819386536153215343926352983286329532913270324231403121303120) = box30493_8_gram161_run32 :=
  run_from_eq row30493Orientation.signs 32 15 0x723171302130321071b631b6b375b1a4b563756276b17631b4314310b375b1a4a184b163b4538153615384924382756276315431712031204310421082655493819386536153215343926352983286329532913270324231403121303120 box30493_8_gram161_run0_eq (box30493_8_gram161_run32_eq)

def box30493_8_gram161 : Tree 12 := .close 47 0x723171302130321071b631b6b375b1a4b563756276b17631b4314310b375b1a4a184b163b4538153615384924382756276315431712031204310421082655493819386536153215343926352983286329532913270324231403121303120
private theorem box30493_8_gram161_checked : box30493_8_gram161.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram153_right = true :=
  Tree.checkToFrom_close_eq box30493_8_gram161_run (by decide +kernel)

def box30493_8_gram153 : Tree 12 := .split 6 0x31204210b375326571532153 2 3 (131956563854981) box30493_8_gram154 box30493_8_gram161
private theorem box30493_8_gram153_checked : box30493_8_gram153.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram152_left = true :=
  Tree.checkToFrom_split_eq box30493_8_gram153_run box30493_8_gram153_left_eq box30493_8_gram153_right_eq box30493_8_gram154_checked box30493_8_gram161_checked

private def box30493_8_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram152_right.bind (run row30493Orientation.signs 2 0xb3753265))).map Grid.toRows)
private def box30493_8_gram162_run0 : Option (Grid 12) := box30493_8_gram162_run0Rows.map Grid.ofRows
private theorem box30493_8_gram162_run0_eq : (box30493_8_gram152_right.bind (run row30493Orientation.signs 2 0xb3753265)) = box30493_8_gram162_run0 := by decide +kernel

private theorem box30493_8_gram162_run : box30493_8_gram152_right.bind (run row30493Orientation.signs 2 0xb3753265) = box30493_8_gram162_run0 :=
  box30493_8_gram162_run0_eq

private def box30493_8_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram162_run0 0 0 2 3 (139365467572308) false).map Grid.toRows)
private def box30493_8_gram162_left : Option (Grid 12) := box30493_8_gram162_leftRows.map Grid.ofRows
private theorem box30493_8_gram162_left_eq : splitChild? row30493Orientation.signs box30493_8_gram162_run0 0 0 2 3 (139365467572308) false = box30493_8_gram162_left := by decide +kernel

private def box30493_8_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram162_run0 0 0 2 3 (139365467572308) true).map Grid.toRows)
private def box30493_8_gram162_right : Option (Grid 12) := box30493_8_gram162_rightRows.map Grid.ofRows
private theorem box30493_8_gram162_right_eq : splitChild? row30493Orientation.signs box30493_8_gram162_run0 0 0 2 3 (139365467572308) true = box30493_8_gram162_right := by decide +kernel

private def box30493_8_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram162_left.bind (run row30493Orientation.signs 1 0x7032))).map Grid.toRows)
private def box30493_8_gram163_run0 : Option (Grid 12) := box30493_8_gram163_run0Rows.map Grid.ofRows
private theorem box30493_8_gram163_run0_eq : (box30493_8_gram162_left.bind (run row30493Orientation.signs 1 0x7032)) = box30493_8_gram163_run0 := by decide +kernel

private theorem box30493_8_gram163_run : box30493_8_gram162_left.bind (run row30493Orientation.signs 1 0x7032) = box30493_8_gram163_run0 :=
  box30493_8_gram163_run0_eq

private def box30493_8_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram163_run0 0 0 3 5 (-37000208619493) false).map Grid.toRows)
private def box30493_8_gram163_left : Option (Grid 12) := box30493_8_gram163_leftRows.map Grid.ofRows
private theorem box30493_8_gram163_left_eq : splitChild? row30493Orientation.signs box30493_8_gram163_run0 0 0 3 5 (-37000208619493) false = box30493_8_gram163_left := by decide +kernel

private def box30493_8_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram163_run0 0 0 3 5 (-37000208619493) true).map Grid.toRows)
private def box30493_8_gram163_right : Option (Grid 12) := box30493_8_gram163_rightRows.map Grid.ofRows
private theorem box30493_8_gram163_right_eq : splitChild? row30493Orientation.signs box30493_8_gram163_run0 0 0 3 5 (-37000208619493) true = box30493_8_gram163_right := by decide +kernel

private def box30493_8_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram163_left.bind (run row30493Orientation.signs 4 0x4031312050732153))).map Grid.toRows)
private def box30493_8_gram164_run0 : Option (Grid 12) := box30493_8_gram164_run0Rows.map Grid.ofRows
private theorem box30493_8_gram164_run0_eq : (box30493_8_gram163_left.bind (run row30493Orientation.signs 4 0x4031312050732153)) = box30493_8_gram164_run0 := by decide +kernel

private theorem box30493_8_gram164_run : box30493_8_gram163_left.bind (run row30493Orientation.signs 4 0x4031312050732153) = box30493_8_gram164_run0 :=
  box30493_8_gram164_run0_eq

private def box30493_8_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram164_run0 0 0 2 3 (127018693960904) false).map Grid.toRows)
private def box30493_8_gram164_left : Option (Grid 12) := box30493_8_gram164_leftRows.map Grid.ofRows
private theorem box30493_8_gram164_left_eq : splitChild? row30493Orientation.signs box30493_8_gram164_run0 0 0 2 3 (127018693960904) false = box30493_8_gram164_left := by decide +kernel

private def box30493_8_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram164_run0 0 0 2 3 (127018693960904) true).map Grid.toRows)
private def box30493_8_gram164_right : Option (Grid 12) := box30493_8_gram164_rightRows.map Grid.ofRows
private theorem box30493_8_gram164_right_eq : splitChild? row30493Orientation.signs box30493_8_gram164_run0 0 0 2 3 (127018693960904) true = box30493_8_gram164_right := by decide +kernel

private def box30493_8_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram164_left.bind (run row30493Orientation.signs 32 0x3210219792b671b531b5b375b265b1a49174b4534382756276b1b9715471b961b53174804210a1b774b571b531b54075b1a49174a1b3b4538492438254314210429774b543b54075b1a4a1848073b4538492438254314210429774b543b59783b453425343825431403174508720421074ba40b843b5b45381538492543181607430807387534382b072873254104210a3b89175a7b387b3b273b853b253b15340517120b375b0758265507386537653715361532153b07263526052753270325032))).map Grid.toRows)
private def box30493_8_gram165_run0 : Option (Grid 12) := box30493_8_gram165_run0Rows.map Grid.ofRows
private theorem box30493_8_gram165_run0_eq : (box30493_8_gram164_left.bind (run row30493Orientation.signs 32 0x3210219792b671b531b5b375b265b1a49174b4534382756276b1b9715471b961b53174804210a1b774b571b531b54075b1a49174a1b3b4538492438254314210429774b543b54075b1a4a1848073b4538492438254314210429774b543b59783b453425343825431403174508720421074ba40b843b5b45381538492543181607430807387534382b072873254104210a3b89175a7b387b3b273b853b253b15340517120b375b0758265507386537653715361532153b07263526052753270325032)) = box30493_8_gram165_run0 := by decide +kernel

private def box30493_8_gram165_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram165_run0.bind (run row30493Orientation.signs 32 0x3210219792b671b531b5b375b265b1a49174b4534382756276b1b9715471b961b53174804210a1b774b571b531b54075b1a49174a1b3b4538492438254314210429774b543b54075b1a4a1848073b4538492438254314210429774b543b59783b453425343825431403174508720421074ba40b843b5b45381538492543181607430))).map Grid.toRows)
private def box30493_8_gram165_run32 : Option (Grid 12) := box30493_8_gram165_run32Rows.map Grid.ofRows
private theorem box30493_8_gram165_run32_eq : (box30493_8_gram165_run0.bind (run row30493Orientation.signs 32 0x3210219792b671b531b5b375b265b1a49174b4534382756276b1b9715471b961b53174804210a1b774b571b531b54075b1a49174a1b3b4538492438254314210429774b543b54075b1a4a1848073b4538492438254314210429774b543b59783b453425343825431403174508720421074ba40b843b5b45381538492543181607430)) = box30493_8_gram165_run32 := by decide +kernel

private def box30493_8_gram165_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram165_run32.bind (run row30493Orientation.signs 32 0x3210219792b671b531b5b375b265b1a49174b4534382756276b1b9715471b961b53174804210a1b774b571b531b54075b1a49174a1b3b45384924382543142104297))).map Grid.toRows)
private def box30493_8_gram165_run64 : Option (Grid 12) := box30493_8_gram165_run64Rows.map Grid.ofRows
private theorem box30493_8_gram165_run64_eq : (box30493_8_gram165_run32.bind (run row30493Orientation.signs 32 0x3210219792b671b531b5b375b265b1a49174b4534382756276b1b9715471b961b53174804210a1b774b571b531b54075b1a49174a1b3b45384924382543142104297)) = box30493_8_gram165_run64 := by decide +kernel

private def box30493_8_gram165_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram165_run64.bind (run row30493Orientation.signs 1 0x3210))).map Grid.toRows)
private def box30493_8_gram165_run96 : Option (Grid 12) := box30493_8_gram165_run96Rows.map Grid.ofRows
private theorem box30493_8_gram165_run96_eq : (box30493_8_gram165_run64.bind (run row30493Orientation.signs 1 0x3210)) = box30493_8_gram165_run96 := by decide +kernel

private theorem box30493_8_gram165_run : box30493_8_gram164_left.bind (run row30493Orientation.signs 97 0x3210219792b671b531b5b375b265b1a49174b4534382756276b1b9715471b961b53174804210a1b774b571b531b54075b1a49174a1b3b4538492438254314210429774b543b54075b1a4a1848073b4538492438254314210429774b543b59783b453425343825431403174508720421074ba40b843b5b45381538492543181607430807387534382b072873254104210a3b89175a7b387b3b273b853b253b15340517120b375b0758265507386537653715361532153b07263526052753270325032) = box30493_8_gram165_run96 :=
  run_from_eq row30493Orientation.signs 32 65 0x3210219792b671b531b5b375b265b1a49174b4534382756276b1b9715471b961b53174804210a1b774b571b531b54075b1a49174a1b3b4538492438254314210429774b543b54075b1a4a1848073b4538492438254314210429774b543b59783b453425343825431403174508720421074ba40b843b5b45381538492543181607430807387534382b072873254104210a3b89175a7b387b3b273b853b253b15340517120b375b0758265507386537653715361532153b07263526052753270325032 box30493_8_gram165_run0_eq (run_from_eq row30493Orientation.signs 32 33 0x3210219792b671b531b5b375b265b1a49174b4534382756276b1b9715471b961b53174804210a1b774b571b531b54075b1a49174a1b3b4538492438254314210429774b543b54075b1a4a1848073b4538492438254314210429774b543b59783b453425343825431403174508720421074ba40b843b5b45381538492543181607430 box30493_8_gram165_run32_eq (run_from_eq row30493Orientation.signs 32 1 0x3210219792b671b531b5b375b265b1a49174b4534382756276b1b9715471b961b53174804210a1b774b571b531b54075b1a49174a1b3b45384924382543142104297 box30493_8_gram165_run64_eq (box30493_8_gram165_run96_eq)))

def box30493_8_gram165 : Tree 12 := .close 97 0x3210219792b671b531b5b375b265b1a49174b4534382756276b1b9715471b961b53174804210a1b774b571b531b54075b1a49174a1b3b4538492438254314210429774b543b54075b1a4a1848073b4538492438254314210429774b543b59783b453425343825431403174508720421074ba40b843b5b45381538492543181607430807387534382b072873254104210a3b89175a7b387b3b273b853b253b15340517120b375b0758265507386537653715361532153b07263526052753270325032
private theorem box30493_8_gram165_checked : box30493_8_gram165.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram164_left = true :=
  Tree.checkToFrom_close_eq box30493_8_gram165_run (by decide +kernel)

private def box30493_8_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram164_right.bind (run row30493Orientation.signs 32 0x31b6b375b1a4a1b3b563756276b1a341b531b43143b5b1a4a184b453b1538492438254318160712054104210b375809361532153438260524051903140313120421082658653765342537153215390726352983275327032503240313120))).map Grid.toRows)
private def box30493_8_gram166_run0 : Option (Grid 12) := box30493_8_gram166_run0Rows.map Grid.ofRows
private theorem box30493_8_gram166_run0_eq : (box30493_8_gram164_right.bind (run row30493Orientation.signs 32 0x31b6b375b1a4a1b3b563756276b1a341b531b43143b5b1a4a184b453b1538492438254318160712054104210b375809361532153438260524051903140313120421082658653765342537153215390726352983275327032503240313120)) = box30493_8_gram166_run0 := by decide +kernel

private def box30493_8_gram166_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram166_run0.bind (run row30493Orientation.signs 15 0x31b6b375b1a4a1b3b563756276b1a341b531b43143b5b1a4a184b453b153))).map Grid.toRows)
private def box30493_8_gram166_run32 : Option (Grid 12) := box30493_8_gram166_run32Rows.map Grid.ofRows
private theorem box30493_8_gram166_run32_eq : (box30493_8_gram166_run0.bind (run row30493Orientation.signs 15 0x31b6b375b1a4a1b3b563756276b1a341b531b43143b5b1a4a184b453b153)) = box30493_8_gram166_run32 := by decide +kernel

private theorem box30493_8_gram166_run : box30493_8_gram164_right.bind (run row30493Orientation.signs 47 0x31b6b375b1a4a1b3b563756276b1a341b531b43143b5b1a4a184b453b1538492438254318160712054104210b375809361532153438260524051903140313120421082658653765342537153215390726352983275327032503240313120) = box30493_8_gram166_run32 :=
  run_from_eq row30493Orientation.signs 32 15 0x31b6b375b1a4a1b3b563756276b1a341b531b43143b5b1a4a184b453b1538492438254318160712054104210b375809361532153438260524051903140313120421082658653765342537153215390726352983275327032503240313120 box30493_8_gram166_run0_eq (box30493_8_gram166_run32_eq)

def box30493_8_gram166 : Tree 12 := .close 47 0x31b6b375b1a4a1b3b563756276b1a341b531b43143b5b1a4a184b453b1538492438254318160712054104210b375809361532153438260524051903140313120421082658653765342537153215390726352983275327032503240313120
private theorem box30493_8_gram166_checked : box30493_8_gram166.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram164_right = true :=
  Tree.checkToFrom_close_eq box30493_8_gram166_run (by decide +kernel)

def box30493_8_gram164 : Tree 12 := .split 4 0x4031312050732153 2 3 (127018693960904) box30493_8_gram165 box30493_8_gram166
private theorem box30493_8_gram164_checked : box30493_8_gram164.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram163_left = true :=
  Tree.checkToFrom_split_eq box30493_8_gram164_run box30493_8_gram164_left_eq box30493_8_gram164_right_eq box30493_8_gram165_checked box30493_8_gram166_checked

private def box30493_8_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram163_right.bind (run row30493Orientation.signs 6 0x8492421081b54253b1532153))).map Grid.toRows)
private def box30493_8_gram167_run0 : Option (Grid 12) := box30493_8_gram167_run0Rows.map Grid.ofRows
private theorem box30493_8_gram167_run0_eq : (box30493_8_gram163_right.bind (run row30493Orientation.signs 6 0x8492421081b54253b1532153)) = box30493_8_gram167_run0 := by decide +kernel

private theorem box30493_8_gram167_run : box30493_8_gram163_right.bind (run row30493Orientation.signs 6 0x8492421081b54253b1532153) = box30493_8_gram167_run0 :=
  box30493_8_gram167_run0_eq

private def box30493_8_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram167_run0 0 0 2 3 (127018693960904) false).map Grid.toRows)
private def box30493_8_gram167_left : Option (Grid 12) := box30493_8_gram167_leftRows.map Grid.ofRows
private theorem box30493_8_gram167_left_eq : splitChild? row30493Orientation.signs box30493_8_gram167_run0 0 0 2 3 (127018693960904) false = box30493_8_gram167_left := by decide +kernel

private def box30493_8_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30493Orientation.signs box30493_8_gram167_run0 0 0 2 3 (127018693960904) true).map Grid.toRows)
private def box30493_8_gram167_right : Option (Grid 12) := box30493_8_gram167_rightRows.map Grid.ofRows
private theorem box30493_8_gram167_right_eq : splitChild? row30493Orientation.signs box30493_8_gram167_run0 0 0 2 3 (127018693960904) true = box30493_8_gram167_right := by decide +kernel

private def box30493_8_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram167_left.bind (run row30493Orientation.signs 32 0x7130312021b771b531b5b1a4a1b3b453b153438254313160312054104210a3b840b8a1768265a7b380b3b273b073b853b253715361538492438260524281405186b0a6802160812071204210b375a0735073b063865376532153b07263526052753270325032))).map Grid.toRows)
private def box30493_8_gram168_run0 : Option (Grid 12) := box30493_8_gram168_run0Rows.map Grid.ofRows
private theorem box30493_8_gram168_run0_eq : (box30493_8_gram167_left.bind (run row30493Orientation.signs 32 0x7130312021b771b531b5b1a4a1b3b453b153438254313160312054104210a3b840b8a1768265a7b380b3b273b073b853b253715361538492438260524281405186b0a6802160812071204210b375a0735073b063865376532153b07263526052753270325032)) = box30493_8_gram168_run0 := by decide +kernel

private def box30493_8_gram168_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram168_run0.bind (run row30493Orientation.signs 19 0x7130312021b771b531b5b1a4a1b3b453b153438254313160312054104210a3b840b8a1768265))).map Grid.toRows)
private def box30493_8_gram168_run32 : Option (Grid 12) := box30493_8_gram168_run32Rows.map Grid.ofRows
private theorem box30493_8_gram168_run32_eq : (box30493_8_gram168_run0.bind (run row30493Orientation.signs 19 0x7130312021b771b531b5b1a4a1b3b453b153438254313160312054104210a3b840b8a1768265)) = box30493_8_gram168_run32 := by decide +kernel

private theorem box30493_8_gram168_run : box30493_8_gram167_left.bind (run row30493Orientation.signs 51 0x7130312021b771b531b5b1a4a1b3b453b153438254313160312054104210a3b840b8a1768265a7b380b3b273b073b853b253715361538492438260524281405186b0a6802160812071204210b375a0735073b063865376532153b07263526052753270325032) = box30493_8_gram168_run32 :=
  run_from_eq row30493Orientation.signs 32 19 0x7130312021b771b531b5b1a4a1b3b453b153438254313160312054104210a3b840b8a1768265a7b380b3b273b073b853b253715361538492438260524281405186b0a6802160812071204210b375a0735073b063865376532153b07263526052753270325032 box30493_8_gram168_run0_eq (box30493_8_gram168_run32_eq)

def box30493_8_gram168 : Tree 12 := .close 51 0x7130312021b771b531b5b1a4a1b3b453b153438254313160312054104210a3b840b8a1768265a7b380b3b273b073b853b253715361538492438260524281405186b0a6802160812071204210b375a0735073b063865376532153b07263526052753270325032
private theorem box30493_8_gram168_checked : box30493_8_gram168.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram167_left = true :=
  Tree.checkToFrom_close_eq box30493_8_gram168_run (by decide +kernel)

private def box30493_8_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram167_right.bind (run row30493Orientation.signs 32 0xb1a4a1b3b453a192a982438254314210a3b8a2b7a184a7b3a2b381b3b273b853b253b1539153215384924382405131204210b37554932153983295327532503240313120))).map Grid.toRows)
private def box30493_8_gram169_run0 : Option (Grid 12) := box30493_8_gram169_run0Rows.map Grid.ofRows
private theorem box30493_8_gram169_run0_eq : (box30493_8_gram167_right.bind (run row30493Orientation.signs 32 0xb1a4a1b3b453a192a982438254314210a3b8a2b7a184a7b3a2b381b3b273b853b253b1539153215384924382405131204210b37554932153983295327532503240313120)) = box30493_8_gram169_run0 := by decide +kernel

private def box30493_8_gram169_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram169_run0.bind (run row30493Orientation.signs 2 0xb1a4a1b3))).map Grid.toRows)
private def box30493_8_gram169_run32 : Option (Grid 12) := box30493_8_gram169_run32Rows.map Grid.ofRows
private theorem box30493_8_gram169_run32_eq : (box30493_8_gram169_run0.bind (run row30493Orientation.signs 2 0xb1a4a1b3)) = box30493_8_gram169_run32 := by decide +kernel

private theorem box30493_8_gram169_run : box30493_8_gram167_right.bind (run row30493Orientation.signs 34 0xb1a4a1b3b453a192a982438254314210a3b8a2b7a184a7b3a2b381b3b273b853b253b1539153215384924382405131204210b37554932153983295327532503240313120) = box30493_8_gram169_run32 :=
  run_from_eq row30493Orientation.signs 32 2 0xb1a4a1b3b453a192a982438254314210a3b8a2b7a184a7b3a2b381b3b273b853b253b1539153215384924382405131204210b37554932153983295327532503240313120 box30493_8_gram169_run0_eq (box30493_8_gram169_run32_eq)

def box30493_8_gram169 : Tree 12 := .close 34 0xb1a4a1b3b453a192a982438254314210a3b8a2b7a184a7b3a2b381b3b273b853b253b1539153215384924382405131204210b37554932153983295327532503240313120
private theorem box30493_8_gram169_checked : box30493_8_gram169.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram167_right = true :=
  Tree.checkToFrom_close_eq box30493_8_gram169_run (by decide +kernel)

def box30493_8_gram167 : Tree 12 := .split 6 0x8492421081b54253b1532153 2 3 (127018693960904) box30493_8_gram168 box30493_8_gram169
private theorem box30493_8_gram167_checked : box30493_8_gram167.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram163_right = true :=
  Tree.checkToFrom_split_eq box30493_8_gram167_run box30493_8_gram167_left_eq box30493_8_gram167_right_eq box30493_8_gram168_checked box30493_8_gram169_checked

def box30493_8_gram163 : Tree 12 := .split 1 0x7032 3 5 (-37000208619493) box30493_8_gram164 box30493_8_gram167
private theorem box30493_8_gram163_checked : box30493_8_gram163.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram162_left = true :=
  Tree.checkToFrom_split_eq box30493_8_gram163_run box30493_8_gram163_left_eq box30493_8_gram163_right_eq box30493_8_gram164_checked box30493_8_gram167_checked

private def box30493_8_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram162_right.bind (run row30493Orientation.signs 32 0xb071b061706171b5b1a4b453438254314210a1b35493b153615343824031713031204210a398a194a983b073b0639153715321536352983295327032403121303120))).map Grid.toRows)
private def box30493_8_gram170_run0 : Option (Grid 12) := box30493_8_gram170_run0Rows.map Grid.ofRows
private theorem box30493_8_gram170_run0_eq : (box30493_8_gram162_right.bind (run row30493Orientation.signs 32 0xb071b061706171b5b1a4b453438254314210a1b35493b153615343824031713031204210a398a194a983b073b0639153715321536352983295327032403121303120)) = box30493_8_gram170_run0 := by decide +kernel

private def box30493_8_gram170_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30493_8_gram170_run0.bind (run row30493Orientation.signs 1 0xb071))).map Grid.toRows)
private def box30493_8_gram170_run32 : Option (Grid 12) := box30493_8_gram170_run32Rows.map Grid.ofRows
private theorem box30493_8_gram170_run32_eq : (box30493_8_gram170_run0.bind (run row30493Orientation.signs 1 0xb071)) = box30493_8_gram170_run32 := by decide +kernel

private theorem box30493_8_gram170_run : box30493_8_gram162_right.bind (run row30493Orientation.signs 33 0xb071b061706171b5b1a4b453438254314210a1b35493b153615343824031713031204210a398a194a983b073b0639153715321536352983295327032403121303120) = box30493_8_gram170_run32 :=
  run_from_eq row30493Orientation.signs 32 1 0xb071b061706171b5b1a4b453438254314210a1b35493b153615343824031713031204210a398a194a983b073b0639153715321536352983295327032403121303120 box30493_8_gram170_run0_eq (box30493_8_gram170_run32_eq)

def box30493_8_gram170 : Tree 12 := .close 33 0xb071b061706171b5b1a4b453438254314210a1b35493b153615343824031713031204210a398a194a983b073b0639153715321536352983295327032403121303120
private theorem box30493_8_gram170_checked : box30493_8_gram170.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram162_right = true :=
  Tree.checkToFrom_close_eq box30493_8_gram170_run (by decide +kernel)

def box30493_8_gram162 : Tree 12 := .split 2 0xb3753265 2 3 (139365467572308) box30493_8_gram163 box30493_8_gram170
private theorem box30493_8_gram162_checked : box30493_8_gram162.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram152_right = true :=
  Tree.checkToFrom_split_eq box30493_8_gram162_run box30493_8_gram162_left_eq box30493_8_gram162_right_eq box30493_8_gram163_checked box30493_8_gram170_checked

def box30493_8_gram152 : Tree 12 := .split 3 0x403131203265 3 5 (-51769382840894) box30493_8_gram153 box30493_8_gram162
private theorem box30493_8_gram152_checked : box30493_8_gram152.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram150_right = true :=
  Tree.checkToFrom_split_eq box30493_8_gram152_run box30493_8_gram152_left_eq box30493_8_gram152_right_eq box30493_8_gram153_checked box30493_8_gram162_checked

def box30493_8_gram150 : Tree 12 := .split 6 0xb26321539832b36121303120 3 5 (-81307731283696) box30493_8_gram151 box30493_8_gram152
theorem box30493_8_gram150_checked : box30493_8_gram150.checkToFrom row30493Orientation.signs (fun _ => false) box30493_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box30493_8_gram150_run box30493_8_gram150_left_eq box30493_8_gram150_right_eq box30493_8_gram151_checked box30493_8_gram152_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
