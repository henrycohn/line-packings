module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box12.Bounds

/-! # Gram checks for row 27686 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_12_gram691_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram669_right.bind (run row27686Orientation.signs 6 0x849098308493807343717031))).map Grid.toRows)
private def box27686_12_gram691_run0 : Option (Grid 12) := box27686_12_gram691_run0Rows.map Grid.ofRows
private theorem box27686_12_gram691_run0_eq : (box27686_12_gram669_right.bind (run row27686Orientation.signs 6 0x849098308493807343717031)) = box27686_12_gram691_run0 := by decide +kernel

private theorem box27686_12_gram691_run : box27686_12_gram669_right.bind (run row27686Orientation.signs 6 0x849098308493807343717031) = box27686_12_gram691_run0 :=
  box27686_12_gram691_run0_eq

private def box27686_12_gram691_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram691_run0 0 0 1 7 (-43329746641928) false).map Grid.toRows)
private def box27686_12_gram691_left : Option (Grid 12) := box27686_12_gram691_leftRows.map Grid.ofRows
private theorem box27686_12_gram691_left_eq : splitChild? row27686Orientation.signs box27686_12_gram691_run0 0 0 1 7 (-43329746641928) false = box27686_12_gram691_left := by decide +kernel

private def box27686_12_gram691_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram691_run0 0 0 1 7 (-43329746641928) true).map Grid.toRows)
private def box27686_12_gram691_right : Option (Grid 12) := box27686_12_gram691_rightRows.map Grid.ofRows
private theorem box27686_12_gram691_right_eq : splitChild? row27686Orientation.signs box27686_12_gram691_run0 0 0 1 7 (-43329746641928) true = box27686_12_gram691_right := by decide +kernel

private def box27686_12_gram692_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram691_left.bind (run row27686Orientation.signs 16 0x918491748174978391838471874184909180984084a78173807387a1a4717031))).map Grid.toRows)
private def box27686_12_gram692_run0 : Option (Grid 12) := box27686_12_gram692_run0Rows.map Grid.ofRows
private theorem box27686_12_gram692_run0_eq : (box27686_12_gram691_left.bind (run row27686Orientation.signs 16 0x918491748174978391838471874184909180984084a78173807387a1a4717031)) = box27686_12_gram692_run0 := by decide +kernel

private theorem box27686_12_gram692_run : box27686_12_gram691_left.bind (run row27686Orientation.signs 16 0x918491748174978391838471874184909180984084a78173807387a1a4717031) = box27686_12_gram692_run0 :=
  box27686_12_gram692_run0_eq

def box27686_12_gram692 : Tree 12 := .close 16 0x918491748174978391838471874184909180984084a78173807387a1a4717031
private theorem box27686_12_gram692_checked : box27686_12_gram692.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram691_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram692_run (by decide +kernel)

private theorem box27686_12_gram693_run : box27686_12_gram691_right.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram691_right :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram691_right

private def box27686_12_gram693_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram691_right 0 0 1 10 (43329746641927) false).map Grid.toRows)
private def box27686_12_gram693_left : Option (Grid 12) := box27686_12_gram693_leftRows.map Grid.ofRows
private theorem box27686_12_gram693_left_eq : splitChild? row27686Orientation.signs box27686_12_gram691_right 0 0 1 10 (43329746641927) false = box27686_12_gram693_left := by decide +kernel

private def box27686_12_gram693_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram691_right 0 0 1 10 (43329746641927) true).map Grid.toRows)
private def box27686_12_gram693_right : Option (Grid 12) := box27686_12_gram693_rightRows.map Grid.ofRows
private theorem box27686_12_gram693_right_eq : splitChild? row27686Orientation.signs box27686_12_gram691_right 0 0 1 10 (43329746641927) true = box27686_12_gram693_right := by decide +kernel

private def box27686_12_gram694_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram693_left.bind (run row27686Orientation.signs 14 0x76536372708132708173807387a1708176518173807387a175a1a471))).map Grid.toRows)
private def box27686_12_gram694_run0 : Option (Grid 12) := box27686_12_gram694_run0Rows.map Grid.ofRows
private theorem box27686_12_gram694_run0_eq : (box27686_12_gram693_left.bind (run row27686Orientation.signs 14 0x76536372708132708173807387a1708176518173807387a175a1a471)) = box27686_12_gram694_run0 := by decide +kernel

private theorem box27686_12_gram694_run : box27686_12_gram693_left.bind (run row27686Orientation.signs 14 0x76536372708132708173807387a1708176518173807387a175a1a471) = box27686_12_gram694_run0 :=
  box27686_12_gram694_run0_eq

private def box27686_12_gram694_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram694_run0 0 0 3 7 (98244370150290) false).map Grid.toRows)
private def box27686_12_gram694_left : Option (Grid 12) := box27686_12_gram694_leftRows.map Grid.ofRows
private theorem box27686_12_gram694_left_eq : splitChild? row27686Orientation.signs box27686_12_gram694_run0 0 0 3 7 (98244370150290) false = box27686_12_gram694_left := by decide +kernel

private def box27686_12_gram694_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram694_run0 0 0 3 7 (98244370150290) true).map Grid.toRows)
private def box27686_12_gram694_right : Option (Grid 12) := box27686_12_gram694_rightRows.map Grid.ofRows
private theorem box27686_12_gram694_right_eq : splitChild? row27686Orientation.signs box27686_12_gram694_run0 0 0 3 7 (98244370150290) true = box27686_12_gram694_right := by decide +kernel

private def box27686_12_gram695_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram694_left.bind (run row27686Orientation.signs 14 0xb783b183918384736372918032709830b3a8817380737653a3717031))).map Grid.toRows)
private def box27686_12_gram695_run0 : Option (Grid 12) := box27686_12_gram695_run0Rows.map Grid.ofRows
private theorem box27686_12_gram695_run0_eq : (box27686_12_gram694_left.bind (run row27686Orientation.signs 14 0xb783b183918384736372918032709830b3a8817380737653a3717031)) = box27686_12_gram695_run0 := by decide +kernel

private theorem box27686_12_gram695_run : box27686_12_gram694_left.bind (run row27686Orientation.signs 14 0xb783b183918384736372918032709830b3a8817380737653a3717031) = box27686_12_gram695_run0 :=
  box27686_12_gram695_run0_eq

private def box27686_12_gram695_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram695_run0 0 0 1 7 (-31696927363953) false).map Grid.toRows)
private def box27686_12_gram695_left : Option (Grid 12) := box27686_12_gram695_leftRows.map Grid.ofRows
private theorem box27686_12_gram695_left_eq : splitChild? row27686Orientation.signs box27686_12_gram695_run0 0 0 1 7 (-31696927363953) false = box27686_12_gram695_left := by decide +kernel

private def box27686_12_gram695_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram695_run0 0 0 1 7 (-31696927363953) true).map Grid.toRows)
private def box27686_12_gram695_right : Option (Grid 12) := box27686_12_gram695_rightRows.map Grid.ofRows
private theorem box27686_12_gram695_right_eq : splitChild? row27686Orientation.signs box27686_12_gram695_run0 0 0 1 7 (-31696927363953) true = box27686_12_gram695_right := by decide +kernel

private def box27686_12_gram696_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram695_left.bind (run row27686Orientation.signs 6 0x917497839183817398719741))).map Grid.toRows)
private def box27686_12_gram696_run0 : Option (Grid 12) := box27686_12_gram696_run0Rows.map Grid.ofRows
private theorem box27686_12_gram696_run0_eq : (box27686_12_gram695_left.bind (run row27686Orientation.signs 6 0x917497839183817398719741)) = box27686_12_gram696_run0 := by decide +kernel

private theorem box27686_12_gram696_run : box27686_12_gram695_left.bind (run row27686Orientation.signs 6 0x917497839183817398719741) = box27686_12_gram696_run0 :=
  box27686_12_gram696_run0_eq

def box27686_12_gram696 : Tree 12 := .close 6 0x917497839183817398719741
private theorem box27686_12_gram696_checked : box27686_12_gram696.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram695_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram696_run (by decide +kernel)

private def box27686_12_gram697_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram695_right.bind (run row27686Orientation.signs 32 0x32103287218782b6b2538640b3a8b586528664a58573827352738073a653607287a184a14081ba71537185417541849063708640608764a5b193b183918381732173a6537653b78140815471537175419831849063703270b3a8b19380737653607287a175a184a1a471a3717031))).map Grid.toRows)
private def box27686_12_gram697_run0 : Option (Grid 12) := box27686_12_gram697_run0Rows.map Grid.ofRows
private theorem box27686_12_gram697_run0_eq : (box27686_12_gram695_right.bind (run row27686Orientation.signs 32 0x32103287218782b6b2538640b3a8b586528664a58573827352738073a653607287a184a14081ba71537185417541849063708640608764a5b193b183918381732173a6537653b78140815471537175419831849063703270b3a8b19380737653607287a175a184a1a471a3717031)) = box27686_12_gram697_run0 := by decide +kernel

private def box27686_12_gram697_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram697_run0.bind (run row27686Orientation.signs 23 0x32103287218782b6b2538640b3a8b586528664a58573827352738073a653607287a184a14081ba71537185417541))).map Grid.toRows)
private def box27686_12_gram697_run32 : Option (Grid 12) := box27686_12_gram697_run32Rows.map Grid.ofRows
private theorem box27686_12_gram697_run32_eq : (box27686_12_gram697_run0.bind (run row27686Orientation.signs 23 0x32103287218782b6b2538640b3a8b586528664a58573827352738073a653607287a184a14081ba71537185417541)) = box27686_12_gram697_run32 := by decide +kernel

private theorem box27686_12_gram697_run : box27686_12_gram695_right.bind (run row27686Orientation.signs 55 0x32103287218782b6b2538640b3a8b586528664a58573827352738073a653607287a184a14081ba71537185417541849063708640608764a5b193b183918381732173a6537653b78140815471537175419831849063703270b3a8b19380737653607287a175a184a1a471a3717031) = box27686_12_gram697_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x32103287218782b6b2538640b3a8b586528664a58573827352738073a653607287a184a14081ba71537185417541849063708640608764a5b193b183918381732173a6537653b78140815471537175419831849063703270b3a8b19380737653607287a175a184a1a471a3717031 box27686_12_gram697_run0_eq (box27686_12_gram697_run32_eq)

def box27686_12_gram697 : Tree 12 := .close 55 0x32103287218782b6b2538640b3a8b586528664a58573827352738073a653607287a184a14081ba71537185417541849063708640608764a5b193b183918381732173a6537653b78140815471537175419831849063703270b3a8b19380737653607287a175a184a1a471a3717031
private theorem box27686_12_gram697_checked : box27686_12_gram697.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram695_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram697_run (by decide +kernel)

def box27686_12_gram695 : Tree 12 := .split 14 0xb783b183918384736372918032709830b3a8817380737653a3717031 1 7 (-31696927363953) box27686_12_gram696 box27686_12_gram697
private theorem box27686_12_gram695_checked : box27686_12_gram695.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram694_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram695_run box27686_12_gram695_left_eq box27686_12_gram695_right_eq box27686_12_gram696_checked box27686_12_gram697_checked

private def box27686_12_gram698_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram694_right.bind (run row27686Orientation.signs 32 0x918398b0b0626087b25376326387b5865286763263708640638764a58273a653763254a1a48140818490637063b996b8b398b0986087763284a198319031803163703270864063b996b8b39864a5918385738173a6537653607287a184a154a182a1a4817081408185419831803184906370864064a591838173a6537653607287a184a154a1a481708140819831803184906370817376536372607287a184a17081408198319031803132709183b083527381737653637287a184a17081918032709830b3a884738173807376536372a37170313270))).map Grid.toRows)
private def box27686_12_gram698_run0 : Option (Grid 12) := box27686_12_gram698_run0Rows.map Grid.ofRows
private theorem box27686_12_gram698_run0_eq : (box27686_12_gram694_right.bind (run row27686Orientation.signs 32 0x918398b0b0626087b25376326387b5865286763263708640638764a58273a653763254a1a48140818490637063b996b8b398b0986087763284a198319031803163703270864063b996b8b39864a5918385738173a6537653607287a184a154a182a1a4817081408185419831803184906370864064a591838173a6537653607287a184a154a1a481708140819831803184906370817376536372607287a184a17081408198319031803132709183b083527381737653637287a184a17081918032709830b3a884738173807376536372a37170313270)) = box27686_12_gram698_run0 := by decide +kernel

private def box27686_12_gram698_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram698_run0.bind (run row27686Orientation.signs 32 0x918398b0b0626087b25376326387b5865286763263708640638764a58273a653763254a1a48140818490637063b996b8b398b0986087763284a198319031803163703270864063b996b8b39864a5918385738173a6537653607287a184a154a182a1a4817081408185419831803184906370864064a591838173a6537653607287a184a154a1a4817081408198318031849063708173))).map Grid.toRows)
private def box27686_12_gram698_run32 : Option (Grid 12) := box27686_12_gram698_run32Rows.map Grid.ofRows
private theorem box27686_12_gram698_run32_eq : (box27686_12_gram698_run0.bind (run row27686Orientation.signs 32 0x918398b0b0626087b25376326387b5865286763263708640638764a58273a653763254a1a48140818490637063b996b8b398b0986087763284a198319031803163703270864063b996b8b39864a5918385738173a6537653607287a184a154a182a1a4817081408185419831803184906370864064a591838173a6537653607287a184a154a1a4817081408198318031849063708173)) = box27686_12_gram698_run32 := by decide +kernel

private def box27686_12_gram698_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram698_run32.bind (run row27686Orientation.signs 32 0x918398b0b0626087b25376326387b5865286763263708640638764a58273a653763254a1a48140818490637063b996b8b398b0986087763284a198319031803163703270864063b996b8b39864a5918385738173a653))).map Grid.toRows)
private def box27686_12_gram698_run64 : Option (Grid 12) := box27686_12_gram698_run64Rows.map Grid.ofRows
private theorem box27686_12_gram698_run64_eq : (box27686_12_gram698_run32.bind (run row27686Orientation.signs 32 0x918398b0b0626087b25376326387b5865286763263708640638764a58273a653763254a1a48140818490637063b996b8b398b0986087763284a198319031803163703270864063b996b8b39864a5918385738173a653)) = box27686_12_gram698_run64 := by decide +kernel

private def box27686_12_gram698_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram698_run64.bind (run row27686Orientation.signs 11 0x918398b0b0626087b25376326387b586528676326370))).map Grid.toRows)
private def box27686_12_gram698_run96 : Option (Grid 12) := box27686_12_gram698_run96Rows.map Grid.ofRows
private theorem box27686_12_gram698_run96_eq : (box27686_12_gram698_run64.bind (run row27686Orientation.signs 11 0x918398b0b0626087b25376326387b586528676326370)) = box27686_12_gram698_run96 := by decide +kernel

private theorem box27686_12_gram698_run : box27686_12_gram694_right.bind (run row27686Orientation.signs 107 0x918398b0b0626087b25376326387b5865286763263708640638764a58273a653763254a1a48140818490637063b996b8b398b0986087763284a198319031803163703270864063b996b8b39864a5918385738173a6537653607287a184a154a182a1a4817081408185419831803184906370864064a591838173a6537653607287a184a154a1a481708140819831803184906370817376536372607287a184a17081408198319031803132709183b083527381737653637287a184a17081918032709830b3a884738173807376536372a37170313270) = box27686_12_gram698_run96 :=
  run_from_eq row27686Orientation.signs 32 75 0x918398b0b0626087b25376326387b5865286763263708640638764a58273a653763254a1a48140818490637063b996b8b398b0986087763284a198319031803163703270864063b996b8b39864a5918385738173a6537653607287a184a154a182a1a4817081408185419831803184906370864064a591838173a6537653607287a184a154a1a481708140819831803184906370817376536372607287a184a17081408198319031803132709183b083527381737653637287a184a17081918032709830b3a884738173807376536372a37170313270 box27686_12_gram698_run0_eq (run_from_eq row27686Orientation.signs 32 43 0x918398b0b0626087b25376326387b5865286763263708640638764a58273a653763254a1a48140818490637063b996b8b398b0986087763284a198319031803163703270864063b996b8b39864a5918385738173a6537653607287a184a154a182a1a4817081408185419831803184906370864064a591838173a6537653607287a184a154a1a4817081408198318031849063708173 box27686_12_gram698_run32_eq (run_from_eq row27686Orientation.signs 32 11 0x918398b0b0626087b25376326387b5865286763263708640638764a58273a653763254a1a48140818490637063b996b8b398b0986087763284a198319031803163703270864063b996b8b39864a5918385738173a653 box27686_12_gram698_run64_eq (box27686_12_gram698_run96_eq)))

def box27686_12_gram698 : Tree 12 := .close 107 0x918398b0b0626087b25376326387b5865286763263708640638764a58273a653763254a1a48140818490637063b996b8b398b0986087763284a198319031803163703270864063b996b8b39864a5918385738173a6537653607287a184a154a182a1a4817081408185419831803184906370864064a591838173a6537653607287a184a154a1a481708140819831803184906370817376536372607287a184a17081408198319031803132709183b083527381737653637287a184a17081918032709830b3a884738173807376536372a37170313270
private theorem box27686_12_gram698_checked : box27686_12_gram698.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram694_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram698_run (by decide +kernel)

def box27686_12_gram694 : Tree 12 := .split 14 0x76536372708132708173807387a1708176518173807387a175a1a471 3 7 (98244370150290) box27686_12_gram695 box27686_12_gram698
private theorem box27686_12_gram694_checked : box27686_12_gram694.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram693_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram694_run box27686_12_gram694_left_eq box27686_12_gram694_right_eq box27686_12_gram695_checked box27686_12_gram698_checked

private theorem box27686_12_gram699_run : box27686_12_gram693_right.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram693_right :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram693_right

private def box27686_12_gram699_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram693_right 0 0 3 7 (98244370150290) false).map Grid.toRows)
private def box27686_12_gram699_left : Option (Grid 12) := box27686_12_gram699_leftRows.map Grid.ofRows
private theorem box27686_12_gram699_left_eq : splitChild? row27686Orientation.signs box27686_12_gram693_right 0 0 3 7 (98244370150290) false = box27686_12_gram699_left := by decide +kernel

private def box27686_12_gram699_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram693_right 0 0 3 7 (98244370150290) true).map Grid.toRows)
private def box27686_12_gram699_right : Option (Grid 12) := box27686_12_gram699_rightRows.map Grid.ofRows
private theorem box27686_12_gram699_right_eq : splitChild? row27686Orientation.signs box27686_12_gram693_right 0 0 3 7 (98244370150290) true = box27686_12_gram699_right := by decide +kernel

private def box27686_12_gram700_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram699_left.bind (run row27686Orientation.signs 3 0x978398308073))).map Grid.toRows)
private def box27686_12_gram700_run0 : Option (Grid 12) := box27686_12_gram700_run0Rows.map Grid.ofRows
private theorem box27686_12_gram700_run0_eq : (box27686_12_gram699_left.bind (run row27686Orientation.signs 3 0x978398308073)) = box27686_12_gram700_run0 := by decide +kernel

private theorem box27686_12_gram700_run : box27686_12_gram699_left.bind (run row27686Orientation.signs 3 0x978398308073) = box27686_12_gram700_run0 :=
  box27686_12_gram700_run0_eq

private def box27686_12_gram700_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram700_run0 0 0 1 7 (-31696927363953) false).map Grid.toRows)
private def box27686_12_gram700_left : Option (Grid 12) := box27686_12_gram700_leftRows.map Grid.ofRows
private theorem box27686_12_gram700_left_eq : splitChild? row27686Orientation.signs box27686_12_gram700_run0 0 0 1 7 (-31696927363953) false = box27686_12_gram700_left := by decide +kernel

private def box27686_12_gram700_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram700_run0 0 0 1 7 (-31696927363953) true).map Grid.toRows)
private def box27686_12_gram700_right : Option (Grid 12) := box27686_12_gram700_rightRows.map Grid.ofRows
private theorem box27686_12_gram700_right_eq : splitChild? row27686Orientation.signs box27686_12_gram700_run0 0 0 1 7 (-31696927363953) true = box27686_12_gram700_right := by decide +kernel

private def box27686_12_gram701_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram700_left.bind (run row27686Orientation.signs 24 0x81748493817387a143914371719491748193978391838173984387a184a14371973184a743a7917491738173a471a371))).map Grid.toRows)
private def box27686_12_gram701_run0 : Option (Grid 12) := box27686_12_gram701_run0Rows.map Grid.ofRows
private theorem box27686_12_gram701_run0_eq : (box27686_12_gram700_left.bind (run row27686Orientation.signs 24 0x81748493817387a143914371719491748193978391838173984387a184a14371973184a743a7917491738173a471a371)) = box27686_12_gram701_run0 := by decide +kernel

private theorem box27686_12_gram701_run : box27686_12_gram700_left.bind (run row27686Orientation.signs 24 0x81748493817387a143914371719491748193978391838173984387a184a14371973184a743a7917491738173a471a371) = box27686_12_gram701_run0 :=
  box27686_12_gram701_run0_eq

def box27686_12_gram701 : Tree 12 := .close 24 0x81748493817387a143914371719491748193978391838173984387a184a14371973184a743a7917491738173a471a371
private theorem box27686_12_gram701_checked : box27686_12_gram701.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram700_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram701_run (by decide +kernel)

private def box27686_12_gram702_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram700_right.bind (run row27686Orientation.signs 31 0x76536072632076536072632076536072632076536072632076536072632076536072632076536372607285715371849032708473817387a175a140717031))).map Grid.toRows)
private def box27686_12_gram702_run0 : Option (Grid 12) := box27686_12_gram702_run0Rows.map Grid.ofRows
private theorem box27686_12_gram702_run0_eq : (box27686_12_gram700_right.bind (run row27686Orientation.signs 31 0x76536072632076536072632076536072632076536072632076536072632076536072632076536372607285715371849032708473817387a175a140717031)) = box27686_12_gram702_run0 := by decide +kernel

private theorem box27686_12_gram702_run : box27686_12_gram700_right.bind (run row27686Orientation.signs 31 0x76536072632076536072632076536072632076536072632076536072632076536072632076536372607285715371849032708473817387a175a140717031) = box27686_12_gram702_run0 :=
  box27686_12_gram702_run0_eq

private def box27686_12_gram702_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram702_run0 0 0 1 10 (54962565919902) false).map Grid.toRows)
private def box27686_12_gram702_left : Option (Grid 12) := box27686_12_gram702_leftRows.map Grid.ofRows
private theorem box27686_12_gram702_left_eq : splitChild? row27686Orientation.signs box27686_12_gram702_run0 0 0 1 10 (54962565919902) false = box27686_12_gram702_left := by decide +kernel

private def box27686_12_gram702_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram702_run0 0 0 1 10 (54962565919902) true).map Grid.toRows)
private def box27686_12_gram702_right : Option (Grid 12) := box27686_12_gram702_rightRows.map Grid.ofRows
private theorem box27686_12_gram702_right_eq : splitChild? row27686Orientation.signs box27686_12_gram702_run0 0 0 1 10 (54962565919902) true = box27686_12_gram702_right := by decide +kernel

private def box27686_12_gram703_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram702_left.bind (run row27686Orientation.signs 32 0x861086b996b86187608798b6967561759783807396536072763287a1867195416370984096b8638761759183867381736173607276324081849063709840638760876072763287a184a14081849063709840864063a8a685857381738073a6537653607287a185a184a14081547153716451849091806370864064a561a5a685857381738073a6537653607287a185a175a184a154a1a471a3716320))).map Grid.toRows)
private def box27686_12_gram703_run0 : Option (Grid 12) := box27686_12_gram703_run0Rows.map Grid.ofRows
private theorem box27686_12_gram703_run0_eq : (box27686_12_gram702_left.bind (run row27686Orientation.signs 32 0x861086b996b86187608798b6967561759783807396536072763287a1867195416370984096b8638761759183867381736173607276324081849063709840638760876072763287a184a14081849063709840864063a8a685857381738073a6537653607287a185a184a14081547153716451849091806370864064a561a5a685857381738073a6537653607287a185a175a184a154a1a471a3716320)) = box27686_12_gram703_run0 := by decide +kernel

private def box27686_12_gram703_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram703_run0.bind (run row27686Orientation.signs 32 0x861086b996b86187608798b6967561759783807396536072763287a1867195416370984096b8638761759183867381736173607276324081849063709840638760876072763287a184a14081849063709840864063a8a68585738173))).map Grid.toRows)
private def box27686_12_gram703_run32 : Option (Grid 12) := box27686_12_gram703_run32Rows.map Grid.ofRows
private theorem box27686_12_gram703_run32_eq : (box27686_12_gram703_run0.bind (run row27686Orientation.signs 32 0x861086b996b86187608798b6967561759783807396536072763287a1867195416370984096b8638761759183867381736173607276324081849063709840638760876072763287a184a14081849063709840864063a8a68585738173)) = box27686_12_gram703_run32 := by decide +kernel

private def box27686_12_gram703_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram703_run32.bind (run row27686Orientation.signs 14 0x861086b996b86187608798b6967561759783807396536072763287a1))).map Grid.toRows)
private def box27686_12_gram703_run64 : Option (Grid 12) := box27686_12_gram703_run64Rows.map Grid.ofRows
private theorem box27686_12_gram703_run64_eq : (box27686_12_gram703_run32.bind (run row27686Orientation.signs 14 0x861086b996b86187608798b6967561759783807396536072763287a1)) = box27686_12_gram703_run64 := by decide +kernel

private theorem box27686_12_gram703_run : box27686_12_gram702_left.bind (run row27686Orientation.signs 78 0x861086b996b86187608798b6967561759783807396536072763287a1867195416370984096b8638761759183867381736173607276324081849063709840638760876072763287a184a14081849063709840864063a8a685857381738073a6537653607287a185a184a14081547153716451849091806370864064a561a5a685857381738073a6537653607287a185a175a184a154a1a471a3716320) = box27686_12_gram703_run64 :=
  run_from_eq row27686Orientation.signs 32 46 0x861086b996b86187608798b6967561759783807396536072763287a1867195416370984096b8638761759183867381736173607276324081849063709840638760876072763287a184a14081849063709840864063a8a685857381738073a6537653607287a185a184a14081547153716451849091806370864064a561a5a685857381738073a6537653607287a185a175a184a154a1a471a3716320 box27686_12_gram703_run0_eq (run_from_eq row27686Orientation.signs 32 14 0x861086b996b86187608798b6967561759783807396536072763287a1867195416370984096b8638761759183867381736173607276324081849063709840638760876072763287a184a14081849063709840864063a8a68585738173 box27686_12_gram703_run32_eq (box27686_12_gram703_run64_eq))

def box27686_12_gram703 : Tree 12 := .close 78 0x861086b996b86187608798b6967561759783807396536072763287a1867195416370984096b8638761759183867381736173607276324081849063709840638760876072763287a184a14081849063709840864063a8a685857381738073a6537653607287a185a184a14081547153716451849091806370864064a561a5a685857381738073a6537653607287a185a175a184a154a1a471a3716320
private theorem box27686_12_gram703_checked : box27686_12_gram703.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram702_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram703_run (by decide +kernel)

private def box27686_12_gram704_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram702_right.bind (run row27686Orientation.signs 11 0x97834081645184a15471983084a7807387a175a1a471))).map Grid.toRows)
private def box27686_12_gram704_run0 : Option (Grid 12) := box27686_12_gram704_run0Rows.map Grid.ofRows
private theorem box27686_12_gram704_run0_eq : (box27686_12_gram702_right.bind (run row27686Orientation.signs 11 0x97834081645184a15471983084a7807387a175a1a471)) = box27686_12_gram704_run0 := by decide +kernel

private theorem box27686_12_gram704_run : box27686_12_gram702_right.bind (run row27686Orientation.signs 11 0x97834081645184a15471983084a7807387a175a1a471) = box27686_12_gram704_run0 :=
  box27686_12_gram704_run0_eq

private def box27686_12_gram704_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram704_run0 0 0 3 7 (92247434240107) false).map Grid.toRows)
private def box27686_12_gram704_left : Option (Grid 12) := box27686_12_gram704_leftRows.map Grid.ofRows
private theorem box27686_12_gram704_left_eq : splitChild? row27686Orientation.signs box27686_12_gram704_run0 0 0 3 7 (92247434240107) false = box27686_12_gram704_left := by decide +kernel

private def box27686_12_gram704_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram704_run0 0 0 3 7 (92247434240107) true).map Grid.toRows)
private def box27686_12_gram704_right : Option (Grid 12) := box27686_12_gram704_rightRows.map Grid.ofRows
private theorem box27686_12_gram704_right_eq : splitChild? row27686Orientation.signs box27686_12_gram704_run0 0 0 3 7 (92247434240107) true = box27686_12_gram704_right := by decide +kernel

private def box27686_12_gram705_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram704_left.bind (run row27686Orientation.signs 32 0x98b69675978386736352763287a19541984096b863a8528686a5a6858265918385738273527381738073a653635287a185a184a1408132709840527391738173a371537170313270))).map Grid.toRows)
private def box27686_12_gram705_run0 : Option (Grid 12) := box27686_12_gram705_run0Rows.map Grid.ofRows
private theorem box27686_12_gram705_run0_eq : (box27686_12_gram704_left.bind (run row27686Orientation.signs 32 0x98b69675978386736352763287a19541984096b863a8528686a5a6858265918385738273527381738073a653635287a185a184a1408132709840527391738173a371537170313270)) = box27686_12_gram705_run0 := by decide +kernel

private def box27686_12_gram705_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram705_run0.bind (run row27686Orientation.signs 4 0x98b6967597838673))).map Grid.toRows)
private def box27686_12_gram705_run32 : Option (Grid 12) := box27686_12_gram705_run32Rows.map Grid.ofRows
private theorem box27686_12_gram705_run32_eq : (box27686_12_gram705_run0.bind (run row27686Orientation.signs 4 0x98b6967597838673)) = box27686_12_gram705_run32 := by decide +kernel

private theorem box27686_12_gram705_run : box27686_12_gram704_left.bind (run row27686Orientation.signs 36 0x98b69675978386736352763287a19541984096b863a8528686a5a6858265918385738273527381738073a653635287a185a184a1408132709840527391738173a371537170313270) = box27686_12_gram705_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x98b69675978386736352763287a19541984096b863a8528686a5a6858265918385738273527381738073a653635287a185a184a1408132709840527391738173a371537170313270 box27686_12_gram705_run0_eq (box27686_12_gram705_run32_eq)

def box27686_12_gram705 : Tree 12 := .close 36 0x98b69675978386736352763287a19541984096b863a8528686a5a6858265918385738273527381738073a653635287a185a184a1408132709840527391738173a371537170313270
private theorem box27686_12_gram705_checked : box27686_12_gram705.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram704_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram705_run (by decide +kernel)

private def box27686_12_gram706_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram704_right.bind (run row27686Orientation.signs 32 0x98b68673965363527632954196b86387528686757632984063a8a685826591838573a653635287a185a184a13270864064a582735273917381738073a6536072a37153717031))).map Grid.toRows)
private def box27686_12_gram706_run0 : Option (Grid 12) := box27686_12_gram706_run0Rows.map Grid.ofRows
private theorem box27686_12_gram706_run0_eq : (box27686_12_gram704_right.bind (run row27686Orientation.signs 32 0x98b68673965363527632954196b86387528686757632984063a8a685826591838573a653635287a185a184a13270864064a582735273917381738073a6536072a37153717031)) = box27686_12_gram706_run0 := by decide +kernel

private def box27686_12_gram706_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram706_run0.bind (run row27686Orientation.signs 3 0x98b686739653))).map Grid.toRows)
private def box27686_12_gram706_run32 : Option (Grid 12) := box27686_12_gram706_run32Rows.map Grid.ofRows
private theorem box27686_12_gram706_run32_eq : (box27686_12_gram706_run0.bind (run row27686Orientation.signs 3 0x98b686739653)) = box27686_12_gram706_run32 := by decide +kernel

private theorem box27686_12_gram706_run : box27686_12_gram704_right.bind (run row27686Orientation.signs 35 0x98b68673965363527632954196b86387528686757632984063a8a685826591838573a653635287a185a184a13270864064a582735273917381738073a6536072a37153717031) = box27686_12_gram706_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x98b68673965363527632954196b86387528686757632984063a8a685826591838573a653635287a185a184a13270864064a582735273917381738073a6536072a37153717031 box27686_12_gram706_run0_eq (box27686_12_gram706_run32_eq)

def box27686_12_gram706 : Tree 12 := .close 35 0x98b68673965363527632954196b86387528686757632984063a8a685826591838573a653635287a185a184a13270864064a582735273917381738073a6536072a37153717031
private theorem box27686_12_gram706_checked : box27686_12_gram706.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram704_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram706_run (by decide +kernel)

def box27686_12_gram704 : Tree 12 := .split 11 0x97834081645184a15471983084a7807387a175a1a471 3 7 (92247434240107) box27686_12_gram705 box27686_12_gram706
private theorem box27686_12_gram704_checked : box27686_12_gram704.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram702_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram704_run box27686_12_gram704_left_eq box27686_12_gram704_right_eq box27686_12_gram705_checked box27686_12_gram706_checked

def box27686_12_gram702 : Tree 12 := .split 31 0x76536072632076536072632076536072632076536072632076536072632076536072632076536372607285715371849032708473817387a175a140717031 1 10 (54962565919902) box27686_12_gram703 box27686_12_gram704
private theorem box27686_12_gram702_checked : box27686_12_gram702.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram700_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram702_run box27686_12_gram702_left_eq box27686_12_gram702_right_eq box27686_12_gram703_checked box27686_12_gram704_checked

def box27686_12_gram700 : Tree 12 := .split 3 0x978398308073 1 7 (-31696927363953) box27686_12_gram701 box27686_12_gram702
private theorem box27686_12_gram700_checked : box27686_12_gram700.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram699_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram700_run box27686_12_gram700_left_eq box27686_12_gram700_right_eq box27686_12_gram701_checked box27686_12_gram702_checked

private def box27686_12_gram707_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram699_right.bind (run row27686Orientation.signs 13 0x40819183847392738173807387a1918032709830817380737031))).map Grid.toRows)
private def box27686_12_gram707_run0 : Option (Grid 12) := box27686_12_gram707_run0Rows.map Grid.ofRows
private theorem box27686_12_gram707_run0_eq : (box27686_12_gram699_right.bind (run row27686Orientation.signs 13 0x40819183847392738173807387a1918032709830817380737031)) = box27686_12_gram707_run0 := by decide +kernel

private theorem box27686_12_gram707_run : box27686_12_gram699_right.bind (run row27686Orientation.signs 13 0x40819183847392738173807387a1918032709830817380737031) = box27686_12_gram707_run0 :=
  box27686_12_gram707_run0_eq

private def box27686_12_gram707_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram707_run0 0 0 1 7 (-31696927363953) false).map Grid.toRows)
private def box27686_12_gram707_left : Option (Grid 12) := box27686_12_gram707_leftRows.map Grid.ofRows
private theorem box27686_12_gram707_left_eq : splitChild? row27686Orientation.signs box27686_12_gram707_run0 0 0 1 7 (-31696927363953) false = box27686_12_gram707_left := by decide +kernel

private def box27686_12_gram707_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram707_run0 0 0 1 7 (-31696927363953) true).map Grid.toRows)
private def box27686_12_gram707_right : Option (Grid 12) := box27686_12_gram707_rightRows.map Grid.ofRows
private theorem box27686_12_gram707_right_eq : splitChild? row27686Orientation.signs box27686_12_gram707_run0 0 0 1 7 (-31696927363953) true = box27686_12_gram707_right := by decide +kernel

private def box27686_12_gram708_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram707_left.bind (run row27686Orientation.signs 20 0x81748493817387a14391437143a79174817497839183817387a184a19871a471a371974187318490))).map Grid.toRows)
private def box27686_12_gram708_run0 : Option (Grid 12) := box27686_12_gram708_run0Rows.map Grid.ofRows
private theorem box27686_12_gram708_run0_eq : (box27686_12_gram707_left.bind (run row27686Orientation.signs 20 0x81748493817387a14391437143a79174817497839183817387a184a19871a471a371974187318490)) = box27686_12_gram708_run0 := by decide +kernel

private theorem box27686_12_gram708_run : box27686_12_gram707_left.bind (run row27686Orientation.signs 20 0x81748493817387a14391437143a79174817497839183817387a184a19871a471a371974187318490) = box27686_12_gram708_run0 :=
  box27686_12_gram708_run0_eq

def box27686_12_gram708 : Tree 12 := .close 20 0x81748493817387a14391437143a79174817497839183817387a184a19871a471a371974187318490
private theorem box27686_12_gram708_checked : box27686_12_gram708.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram707_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram708_run (by decide +kernel)

private def box27686_12_gram709_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram707_right.bind (run row27686Orientation.signs 8 0x63202173607285717651327075a17031))).map Grid.toRows)
private def box27686_12_gram709_run0 : Option (Grid 12) := box27686_12_gram709_run0Rows.map Grid.ofRows
private theorem box27686_12_gram709_run0_eq : (box27686_12_gram707_right.bind (run row27686Orientation.signs 8 0x63202173607285717651327075a17031)) = box27686_12_gram709_run0 := by decide +kernel

private theorem box27686_12_gram709_run : box27686_12_gram707_right.bind (run row27686Orientation.signs 8 0x63202173607285717651327075a17031) = box27686_12_gram709_run0 :=
  box27686_12_gram709_run0_eq

private def box27686_12_gram709_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram709_run0 0 0 1 10 (54962565919902) false).map Grid.toRows)
private def box27686_12_gram709_left : Option (Grid 12) := box27686_12_gram709_leftRows.map Grid.ofRows
private theorem box27686_12_gram709_left_eq : splitChild? row27686Orientation.signs box27686_12_gram709_run0 0 0 1 10 (54962565919902) false = box27686_12_gram709_left := by decide +kernel

private def box27686_12_gram709_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram709_run0 0 0 1 10 (54962565919902) true).map Grid.toRows)
private def box27686_12_gram709_right : Option (Grid 12) := box27686_12_gram709_rightRows.map Grid.ofRows
private theorem box27686_12_gram709_right_eq : splitChild? row27686Orientation.signs box27686_12_gram709_run0 0 0 1 10 (54962565919902) true = box27686_12_gram709_right := by decide +kernel

private def box27686_12_gram710_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram709_left.bind (run row27686Orientation.signs 32 0x32103287218782b62173b25332708640b398b58652866084408164518490864064a561a5a6858073a653607287a185a184a182a170814081547153716451983190318490637061a5a685918385738273527381738073765387a185a175a184a154a1a471a371))).map Grid.toRows)
private def box27686_12_gram710_run0 : Option (Grid 12) := box27686_12_gram710_run0Rows.map Grid.ofRows
private theorem box27686_12_gram710_run0_eq : (box27686_12_gram709_left.bind (run row27686Orientation.signs 32 0x32103287218782b62173b25332708640b398b58652866084408164518490864064a561a5a6858073a653607287a185a184a182a170814081547153716451983190318490637061a5a685918385738273527381738073765387a185a175a184a154a1a471a371)) = box27686_12_gram710_run0 := by decide +kernel

private def box27686_12_gram710_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram710_run0.bind (run row27686Orientation.signs 19 0x32103287218782b62173b25332708640b398b58652866084408164518490864064a561a5a685))).map Grid.toRows)
private def box27686_12_gram710_run32 : Option (Grid 12) := box27686_12_gram710_run32Rows.map Grid.ofRows
private theorem box27686_12_gram710_run32_eq : (box27686_12_gram710_run0.bind (run row27686Orientation.signs 19 0x32103287218782b62173b25332708640b398b58652866084408164518490864064a561a5a685)) = box27686_12_gram710_run32 := by decide +kernel

private theorem box27686_12_gram710_run : box27686_12_gram709_left.bind (run row27686Orientation.signs 51 0x32103287218782b62173b25332708640b398b58652866084408164518490864064a561a5a6858073a653607287a185a184a182a170814081547153716451983190318490637061a5a685918385738273527381738073765387a185a175a184a154a1a471a371) = box27686_12_gram710_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x32103287218782b62173b25332708640b398b58652866084408164518490864064a561a5a6858073a653607287a185a184a182a170814081547153716451983190318490637061a5a685918385738273527381738073765387a185a175a184a154a1a471a371 box27686_12_gram710_run0_eq (box27686_12_gram710_run32_eq)

def box27686_12_gram710 : Tree 12 := .close 51 0x32103287218782b62173b25332708640b398b58652866084408164518490864064a561a5a6858073a653607287a185a184a182a170814081547153716451983190318490637061a5a685918385738273527381738073765387a185a175a184a154a1a471a371
private theorem box27686_12_gram710_checked : box27686_12_gram710.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram709_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram710_run (by decide +kernel)

private def box27686_12_gram711_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram709_right.bind (run row27686Orientation.signs 23 0x97839183765387a1a0814081645184a1547153719831849061a5a68585738173a073807387a185a175a1a471a271))).map Grid.toRows)
private def box27686_12_gram711_run0 : Option (Grid 12) := box27686_12_gram711_run0Rows.map Grid.ofRows
private theorem box27686_12_gram711_run0_eq : (box27686_12_gram709_right.bind (run row27686Orientation.signs 23 0x97839183765387a1a0814081645184a1547153719831849061a5a68585738173a073807387a185a175a1a471a271)) = box27686_12_gram711_run0 := by decide +kernel

private theorem box27686_12_gram711_run : box27686_12_gram709_right.bind (run row27686Orientation.signs 23 0x97839183765387a1a0814081645184a1547153719831849061a5a68585738173a073807387a185a175a1a471a271) = box27686_12_gram711_run0 :=
  box27686_12_gram711_run0_eq

private def box27686_12_gram711_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram711_run0 0 0 3 7 (104241306060472) false).map Grid.toRows)
private def box27686_12_gram711_left : Option (Grid 12) := box27686_12_gram711_leftRows.map Grid.ofRows
private theorem box27686_12_gram711_left_eq : splitChild? row27686Orientation.signs box27686_12_gram711_run0 0 0 3 7 (104241306060472) false = box27686_12_gram711_left := by decide +kernel

private def box27686_12_gram711_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram711_run0 0 0 3 7 (104241306060472) true).map Grid.toRows)
private def box27686_12_gram711_right : Option (Grid 12) := box27686_12_gram711_rightRows.map Grid.ofRows
private theorem box27686_12_gram711_right_eq : splitChild? row27686Orientation.signs box27686_12_gram711_run0 0 0 3 7 (104241306060472) true = box27686_12_gram711_right := by decide +kernel

private def box27686_12_gram712_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram711_left.bind (run row27686Orientation.signs 32 0x762176806180876086b996b861876087967561758673607263527632637060a996b863a85286a685a97497838573827321738073a65376536072635287a185a19541983163703270864064a5a983918352738173a0738073a653765363726072a371537170313270))).map Grid.toRows)
private def box27686_12_gram712_run0 : Option (Grid 12) := box27686_12_gram712_run0Rows.map Grid.ofRows
private theorem box27686_12_gram712_run0_eq : (box27686_12_gram711_left.bind (run row27686Orientation.signs 32 0x762176806180876086b996b861876087967561758673607263527632637060a996b863a85286a685a97497838573827321738073a65376536072635287a185a19541983163703270864064a5a983918352738173a0738073a653765363726072a371537170313270)) = box27686_12_gram712_run0 := by decide +kernel

private def box27686_12_gram712_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram712_run0.bind (run row27686Orientation.signs 20 0x762176806180876086b996b861876087967561758673607263527632637060a996b863a85286a685))).map Grid.toRows)
private def box27686_12_gram712_run32 : Option (Grid 12) := box27686_12_gram712_run32Rows.map Grid.ofRows
private theorem box27686_12_gram712_run32_eq : (box27686_12_gram712_run0.bind (run row27686Orientation.signs 20 0x762176806180876086b996b861876087967561758673607263527632637060a996b863a85286a685)) = box27686_12_gram712_run32 := by decide +kernel

private theorem box27686_12_gram712_run : box27686_12_gram711_left.bind (run row27686Orientation.signs 52 0x762176806180876086b996b861876087967561758673607263527632637060a996b863a85286a685a97497838573827321738073a65376536072635287a185a19541983163703270864064a5a983918352738173a0738073a653765363726072a371537170313270) = box27686_12_gram712_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x762176806180876086b996b861876087967561758673607263527632637060a996b863a85286a685a97497838573827321738073a65376536072635287a185a19541983163703270864064a5a983918352738173a0738073a653765363726072a371537170313270 box27686_12_gram712_run0_eq (box27686_12_gram712_run32_eq)

def box27686_12_gram712 : Tree 12 := .close 52 0x762176806180876086b996b861876087967561758673607263527632637060a996b863a85286a685a97497838573827321738073a65376536072635287a185a19541983163703270864064a5a983918352738173a0738073a653765363726072a371537170313270
private theorem box27686_12_gram712_checked : box27686_12_gram712.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram711_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram712_run (by decide +kernel)

private def box27686_12_gram713_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram711_right.bind (run row27686Orientation.signs 32 0x6372763276806370864086b963b960a996b8b39864a5a685a974978385738073967287a185a184a19831973192a03270864064a5a974a98391838173a0738073a65364536072a371637153714371973170316370))).map Grid.toRows)
private def box27686_12_gram713_run0 : Option (Grid 12) := box27686_12_gram713_run0Rows.map Grid.ofRows
private theorem box27686_12_gram713_run0_eq : (box27686_12_gram711_right.bind (run row27686Orientation.signs 32 0x6372763276806370864086b963b960a996b8b39864a5a685a974978385738073967287a185a184a19831973192a03270864064a5a974a98391838173a0738073a65364536072a371637153714371973170316370)) = box27686_12_gram713_run0 := by decide +kernel

private def box27686_12_gram713_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram713_run0.bind (run row27686Orientation.signs 10 0x6372763276806370864086b963b960a996b8b398))).map Grid.toRows)
private def box27686_12_gram713_run32 : Option (Grid 12) := box27686_12_gram713_run32Rows.map Grid.ofRows
private theorem box27686_12_gram713_run32_eq : (box27686_12_gram713_run0.bind (run row27686Orientation.signs 10 0x6372763276806370864086b963b960a996b8b398)) = box27686_12_gram713_run32 := by decide +kernel

private theorem box27686_12_gram713_run : box27686_12_gram711_right.bind (run row27686Orientation.signs 42 0x6372763276806370864086b963b960a996b8b39864a5a685a974978385738073967287a185a184a19831973192a03270864064a5a974a98391838173a0738073a65364536072a371637153714371973170316370) = box27686_12_gram713_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x6372763276806370864086b963b960a996b8b39864a5a685a974978385738073967287a185a184a19831973192a03270864064a5a974a98391838173a0738073a65364536072a371637153714371973170316370 box27686_12_gram713_run0_eq (box27686_12_gram713_run32_eq)

def box27686_12_gram713 : Tree 12 := .close 42 0x6372763276806370864086b963b960a996b8b39864a5a685a974978385738073967287a185a184a19831973192a03270864064a5a974a98391838173a0738073a65364536072a371637153714371973170316370
private theorem box27686_12_gram713_checked : box27686_12_gram713.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram711_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram713_run (by decide +kernel)

def box27686_12_gram711 : Tree 12 := .split 23 0x97839183765387a1a0814081645184a1547153719831849061a5a68585738173a073807387a185a175a1a471a271 3 7 (104241306060472) box27686_12_gram712 box27686_12_gram713
private theorem box27686_12_gram711_checked : box27686_12_gram711.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram709_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram711_run box27686_12_gram711_left_eq box27686_12_gram711_right_eq box27686_12_gram712_checked box27686_12_gram713_checked

def box27686_12_gram709 : Tree 12 := .split 8 0x63202173607285717651327075a17031 1 10 (54962565919902) box27686_12_gram710 box27686_12_gram711
private theorem box27686_12_gram709_checked : box27686_12_gram709.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram707_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram709_run box27686_12_gram709_left_eq box27686_12_gram709_right_eq box27686_12_gram710_checked box27686_12_gram711_checked

def box27686_12_gram707 : Tree 12 := .split 13 0x40819183847392738173807387a1918032709830817380737031 1 7 (-31696927363953) box27686_12_gram708 box27686_12_gram709
private theorem box27686_12_gram707_checked : box27686_12_gram707.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram699_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram707_run box27686_12_gram707_left_eq box27686_12_gram707_right_eq box27686_12_gram708_checked box27686_12_gram709_checked

def box27686_12_gram699 : Tree 12 := .split 0 0x0 3 7 (98244370150290) box27686_12_gram700 box27686_12_gram707
private theorem box27686_12_gram699_checked : box27686_12_gram699.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram693_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram699_run box27686_12_gram699_left_eq box27686_12_gram699_right_eq box27686_12_gram700_checked box27686_12_gram707_checked

def box27686_12_gram693 : Tree 12 := .split 0 0x0 1 10 (43329746641927) box27686_12_gram694 box27686_12_gram699
private theorem box27686_12_gram693_checked : box27686_12_gram693.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram691_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram693_run box27686_12_gram693_left_eq box27686_12_gram693_right_eq box27686_12_gram694_checked box27686_12_gram699_checked

def box27686_12_gram691 : Tree 12 := .split 6 0x849098308493807343717031 1 7 (-43329746641928) box27686_12_gram692 box27686_12_gram693
theorem box27686_12_gram691_checked : box27686_12_gram691.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram669_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram691_run box27686_12_gram691_left_eq box27686_12_gram691_right_eq box27686_12_gram692_checked box27686_12_gram693_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
