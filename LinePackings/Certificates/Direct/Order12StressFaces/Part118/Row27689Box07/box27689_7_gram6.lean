module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box07.Bounds

/-! # Gram checks for row 27689 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27689_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_7_gram5_left.bind (run row27689Orientation.signs 1 0x8271))).map Grid.toRows)
private def box27689_7_gram6_run0 : Option (Grid 12) := box27689_7_gram6_run0Rows.map Grid.ofRows
private theorem box27689_7_gram6_run0_eq : (box27689_7_gram5_left.bind (run row27689Orientation.signs 1 0x8271)) = box27689_7_gram6_run0 := by decide +kernel

private theorem box27689_7_gram6_run : box27689_7_gram5_left.bind (run row27689Orientation.signs 1 0x8271) = box27689_7_gram6_run0 :=
  box27689_7_gram6_run0_eq

private def box27689_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_7_gram6_run0 0 0 3 7 (70838004121503) false).map Grid.toRows)
private def box27689_7_gram6_left : Option (Grid 12) := box27689_7_gram6_leftRows.map Grid.ofRows
private theorem box27689_7_gram6_left_eq : splitChild? row27689Orientation.signs box27689_7_gram6_run0 0 0 3 7 (70838004121503) false = box27689_7_gram6_left := by decide +kernel

private def box27689_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_7_gram6_run0 0 0 3 7 (70838004121503) true).map Grid.toRows)
private def box27689_7_gram6_right : Option (Grid 12) := box27689_7_gram6_rightRows.map Grid.ofRows
private theorem box27689_7_gram6_right_eq : splitChild? row27689Orientation.signs box27689_7_gram6_run0 0 0 3 7 (70838004121503) true = box27689_7_gram6_right := by decide +kernel

private def box27689_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_7_gram6_left.bind (run row27689Orientation.signs 2 0xb37575a3))).map Grid.toRows)
private def box27689_7_gram7_run0 : Option (Grid 12) := box27689_7_gram7_run0Rows.map Grid.ofRows
private theorem box27689_7_gram7_run0_eq : (box27689_7_gram6_left.bind (run row27689Orientation.signs 2 0xb37575a3)) = box27689_7_gram7_run0 := by decide +kernel

private theorem box27689_7_gram7_run : box27689_7_gram6_left.bind (run row27689Orientation.signs 2 0xb37575a3) = box27689_7_gram7_run0 :=
  box27689_7_gram7_run0_eq

private def box27689_7_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_7_gram7_run0 0 0 1 7 (-90745389818229) false).map Grid.toRows)
private def box27689_7_gram7_left : Option (Grid 12) := box27689_7_gram7_leftRows.map Grid.ofRows
private theorem box27689_7_gram7_left_eq : splitChild? row27689Orientation.signs box27689_7_gram7_run0 0 0 1 7 (-90745389818229) false = box27689_7_gram7_left := by decide +kernel

private def box27689_7_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_7_gram7_run0 0 0 1 7 (-90745389818229) true).map Grid.toRows)
private def box27689_7_gram7_right : Option (Grid 12) := box27689_7_gram7_rightRows.map Grid.ofRows
private theorem box27689_7_gram7_right_eq : splitChild? row27689Orientation.signs box27689_7_gram7_run0 0 0 1 7 (-90745389818229) true = box27689_7_gram7_right := by decide +kernel

private def box27689_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_7_gram7_left.bind (run row27689Orientation.signs 4 0xb187437586715471))).map Grid.toRows)
private def box27689_7_gram8_run0 : Option (Grid 12) := box27689_7_gram8_run0Rows.map Grid.ofRows
private theorem box27689_7_gram8_run0_eq : (box27689_7_gram7_left.bind (run row27689Orientation.signs 4 0xb187437586715471)) = box27689_7_gram8_run0 := by decide +kernel

private theorem box27689_7_gram8_run : box27689_7_gram7_left.bind (run row27689Orientation.signs 4 0xb187437586715471) = box27689_7_gram8_run0 :=
  box27689_7_gram8_run0_eq

private def box27689_7_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_7_gram8_run0 0 0 3 7 (48187109742757) false).map Grid.toRows)
private def box27689_7_gram8_left : Option (Grid 12) := box27689_7_gram8_leftRows.map Grid.ofRows
private theorem box27689_7_gram8_left_eq : splitChild? row27689Orientation.signs box27689_7_gram8_run0 0 0 3 7 (48187109742757) false = box27689_7_gram8_left := by decide +kernel

private def box27689_7_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_7_gram8_run0 0 0 3 7 (48187109742757) true).map Grid.toRows)
private def box27689_7_gram8_right : Option (Grid 12) := box27689_7_gram8_rightRows.map Grid.ofRows
private theorem box27689_7_gram8_right_eq : splitChild? row27689Orientation.signs box27689_7_gram8_run0 0 0 3 7 (48187109742757) true = box27689_7_gram8_right := by decide +kernel

private def box27689_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_7_gram8_left.bind (run row27689Orientation.signs 21 0x75a3754375415341543143b9a3b873b8b397ba73b471974097b4b174b493403143b9b387b49343717031))).map Grid.toRows)
private def box27689_7_gram9_run0 : Option (Grid 12) := box27689_7_gram9_run0Rows.map Grid.ofRows
private theorem box27689_7_gram9_run0_eq : (box27689_7_gram8_left.bind (run row27689Orientation.signs 21 0x75a3754375415341543143b9a3b873b8b397ba73b471974097b4b174b493403143b9b387b49343717031)) = box27689_7_gram9_run0 := by decide +kernel

private theorem box27689_7_gram9_run : box27689_7_gram8_left.bind (run row27689Orientation.signs 21 0x75a3754375415341543143b9a3b873b8b397ba73b471974097b4b174b493403143b9b387b49343717031) = box27689_7_gram9_run0 :=
  box27689_7_gram9_run0_eq

def box27689_7_gram9 : Tree 12 := .close 21 0x75a3754375415341543143b9a3b873b8b397ba73b471974097b4b174b493403143b9b387b49343717031
private theorem box27689_7_gram9_checked : box27689_7_gram9.checkToFrom row27689Orientation.signs (fun _ => false) box27689_7_gram8_left = true :=
  Tree.checkToFrom_close_eq box27689_7_gram9_run (by decide +kernel)

private def box27689_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_7_gram8_right.bind (run row27689Orientation.signs 32 0x52b6b57675a3b573b2735273763276b1b7815371b26173513270213063b9a3b832b7b3979685b375ba84b584b174705475a396839873b781967154715371b2617351543170314031b4909740954085a743a7b097a387b58663856185847563754375b174705475a3b0839573857381732173a4538053914386b154715371735143515431703150314031b49032709840974085a743a7b097b387a38761854375b17475a3b083ba7385738173a45380535471537173516351435170515431703150314031b490974085a743a7b387a3876185a47575a3b083805354715371735143517051543170315031403185a743a7b387a38761a5a685a4758475437575a385738073a45354715371735170515431503185a775a343a7a387a17597b49574b4935073a45363715371437175317031))).map Grid.toRows)
private def box27689_7_gram10_run0 : Option (Grid 12) := box27689_7_gram10_run0Rows.map Grid.ofRows
private theorem box27689_7_gram10_run0_eq : (box27689_7_gram8_right.bind (run row27689Orientation.signs 32 0x52b6b57675a3b573b2735273763276b1b7815371b26173513270213063b9a3b832b7b3979685b375ba84b584b174705475a396839873b781967154715371b2617351543170314031b4909740954085a743a7b097a387b58663856185847563754375b174705475a3b0839573857381732173a4538053914386b154715371735143515431703150314031b49032709840974085a743a7b097b387a38761854375b17475a3b083ba7385738173a45380535471537173516351435170515431703150314031b490974085a743a7b387a3876185a47575a3b083805354715371735143517051543170315031403185a743a7b387a38761a5a685a4758475437575a385738073a45354715371735170515431503185a775a343a7a387a17597b49574b4935073a45363715371437175317031)) = box27689_7_gram10_run0 := by decide +kernel

private def box27689_7_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_7_gram10_run0.bind (run row27689Orientation.signs 32 0x52b6b57675a3b573b2735273763276b1b7815371b26173513270213063b9a3b832b7b3979685b375ba84b584b174705475a396839873b781967154715371b2617351543170314031b4909740954085a743a7b097a387b58663856185847563754375b174705475a3b0839573857381732173a4538053914386b154715371735143515431703150314031b49032709840974085a743a7b097b387a38761854375b17475a3b083ba7385738173a45380535471537173516351435170515431703150314031b490974085a743a7b387a3876185a47575a3b083805354715371735143517051543170315031403185a743a7))).map Grid.toRows)
private def box27689_7_gram10_run32 : Option (Grid 12) := box27689_7_gram10_run32Rows.map Grid.ofRows
private theorem box27689_7_gram10_run32_eq : (box27689_7_gram10_run0.bind (run row27689Orientation.signs 32 0x52b6b57675a3b573b2735273763276b1b7815371b26173513270213063b9a3b832b7b3979685b375ba84b584b174705475a396839873b781967154715371b2617351543170314031b4909740954085a743a7b097a387b58663856185847563754375b174705475a3b0839573857381732173a4538053914386b154715371735143515431703150314031b49032709840974085a743a7b097b387a38761854375b17475a3b083ba7385738173a45380535471537173516351435170515431703150314031b490974085a743a7b387a3876185a47575a3b083805354715371735143517051543170315031403185a743a7)) = box27689_7_gram10_run32 := by decide +kernel

private def box27689_7_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_7_gram10_run32.bind (run row27689Orientation.signs 32 0x52b6b57675a3b573b2735273763276b1b7815371b26173513270213063b9a3b832b7b3979685b375ba84b584b174705475a396839873b781967154715371b2617351543170314031b4909740954085a743a7b097a387b58663856185847563754375b174705475a3b0839573857381732173a4538053914386b154715371735143515431703150314031b49032709840974085a743a7b097b387a38761854375b17475a3b083ba7385738173a4538053))).map Grid.toRows)
private def box27689_7_gram10_run64 : Option (Grid 12) := box27689_7_gram10_run64Rows.map Grid.ofRows
private theorem box27689_7_gram10_run64_eq : (box27689_7_gram10_run32.bind (run row27689Orientation.signs 32 0x52b6b57675a3b573b2735273763276b1b7815371b26173513270213063b9a3b832b7b3979685b375ba84b584b174705475a396839873b781967154715371b2617351543170314031b4909740954085a743a7b097a387b58663856185847563754375b174705475a3b0839573857381732173a4538053914386b154715371735143515431703150314031b49032709840974085a743a7b097b387a38761854375b17475a3b083ba7385738173a4538053)) = box27689_7_gram10_run64 := by decide +kernel

private def box27689_7_gram10_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_7_gram10_run64.bind (run row27689Orientation.signs 32 0x52b6b57675a3b573b2735273763276b1b7815371b26173513270213063b9a3b832b7b3979685b375ba84b584b174705475a396839873b781967154715371b2617351543170314031b4909740954085a743a7b097a387b58663856185847563754375b174705475a3b083957385738173))).map Grid.toRows)
private def box27689_7_gram10_run96 : Option (Grid 12) := box27689_7_gram10_run96Rows.map Grid.ofRows
private theorem box27689_7_gram10_run96_eq : (box27689_7_gram10_run64.bind (run row27689Orientation.signs 32 0x52b6b57675a3b573b2735273763276b1b7815371b26173513270213063b9a3b832b7b3979685b375ba84b584b174705475a396839873b781967154715371b2617351543170314031b4909740954085a743a7b097a387b58663856185847563754375b174705475a3b083957385738173)) = box27689_7_gram10_run96 := by decide +kernel

private def box27689_7_gram10_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_7_gram10_run96.bind (run row27689Orientation.signs 24 0x52b6b57675a3b573b2735273763276b1b7815371b26173513270213063b9a3b832b7b3979685b375ba84b584b1747054))).map Grid.toRows)
private def box27689_7_gram10_run128 : Option (Grid 12) := box27689_7_gram10_run128Rows.map Grid.ofRows
private theorem box27689_7_gram10_run128_eq : (box27689_7_gram10_run96.bind (run row27689Orientation.signs 24 0x52b6b57675a3b573b2735273763276b1b7815371b26173513270213063b9a3b832b7b3979685b375ba84b584b1747054)) = box27689_7_gram10_run128 := by decide +kernel

private theorem box27689_7_gram10_run : box27689_7_gram8_right.bind (run row27689Orientation.signs 152 0x52b6b57675a3b573b2735273763276b1b7815371b26173513270213063b9a3b832b7b3979685b375ba84b584b174705475a396839873b781967154715371b2617351543170314031b4909740954085a743a7b097a387b58663856185847563754375b174705475a3b0839573857381732173a4538053914386b154715371735143515431703150314031b49032709840974085a743a7b097b387a38761854375b17475a3b083ba7385738173a45380535471537173516351435170515431703150314031b490974085a743a7b387a3876185a47575a3b083805354715371735143517051543170315031403185a743a7b387a38761a5a685a4758475437575a385738073a45354715371735170515431503185a775a343a7a387a17597b49574b4935073a45363715371437175317031) = box27689_7_gram10_run128 :=
  run_from_eq row27689Orientation.signs 32 120 0x52b6b57675a3b573b2735273763276b1b7815371b26173513270213063b9a3b832b7b3979685b375ba84b584b174705475a396839873b781967154715371b2617351543170314031b4909740954085a743a7b097a387b58663856185847563754375b174705475a3b0839573857381732173a4538053914386b154715371735143515431703150314031b49032709840974085a743a7b097b387a38761854375b17475a3b083ba7385738173a45380535471537173516351435170515431703150314031b490974085a743a7b387a3876185a47575a3b083805354715371735143517051543170315031403185a743a7b387a38761a5a685a4758475437575a385738073a45354715371735170515431503185a775a343a7a387a17597b49574b4935073a45363715371437175317031 box27689_7_gram10_run0_eq (run_from_eq row27689Orientation.signs 32 88 0x52b6b57675a3b573b2735273763276b1b7815371b26173513270213063b9a3b832b7b3979685b375ba84b584b174705475a396839873b781967154715371b2617351543170314031b4909740954085a743a7b097a387b58663856185847563754375b174705475a3b0839573857381732173a4538053914386b154715371735143515431703150314031b49032709840974085a743a7b097b387a38761854375b17475a3b083ba7385738173a45380535471537173516351435170515431703150314031b490974085a743a7b387a3876185a47575a3b083805354715371735143517051543170315031403185a743a7 box27689_7_gram10_run32_eq (run_from_eq row27689Orientation.signs 32 56 0x52b6b57675a3b573b2735273763276b1b7815371b26173513270213063b9a3b832b7b3979685b375ba84b584b174705475a396839873b781967154715371b2617351543170314031b4909740954085a743a7b097a387b58663856185847563754375b174705475a3b0839573857381732173a4538053914386b154715371735143515431703150314031b49032709840974085a743a7b097b387a38761854375b17475a3b083ba7385738173a4538053 box27689_7_gram10_run64_eq (run_from_eq row27689Orientation.signs 32 24 0x52b6b57675a3b573b2735273763276b1b7815371b26173513270213063b9a3b832b7b3979685b375ba84b584b174705475a396839873b781967154715371b2617351543170314031b4909740954085a743a7b097a387b58663856185847563754375b174705475a3b083957385738173 box27689_7_gram10_run96_eq (box27689_7_gram10_run128_eq))))

def box27689_7_gram10 : Tree 12 := .close 152 0x52b6b57675a3b573b2735273763276b1b7815371b26173513270213063b9a3b832b7b3979685b375ba84b584b174705475a396839873b781967154715371b2617351543170314031b4909740954085a743a7b097a387b58663856185847563754375b174705475a3b0839573857381732173a4538053914386b154715371735143515431703150314031b49032709840974085a743a7b097b387a38761854375b17475a3b083ba7385738173a45380535471537173516351435170515431703150314031b490974085a743a7b387a3876185a47575a3b083805354715371735143517051543170315031403185a743a7b387a38761a5a685a4758475437575a385738073a45354715371735170515431503185a775a343a7a387a17597b49574b4935073a45363715371437175317031
private theorem box27689_7_gram10_checked : box27689_7_gram10.checkToFrom row27689Orientation.signs (fun _ => false) box27689_7_gram8_right = true :=
  Tree.checkToFrom_close_eq box27689_7_gram10_run (by decide +kernel)

def box27689_7_gram8 : Tree 12 := .split 4 0xb187437586715471 3 7 (48187109742757) box27689_7_gram9 box27689_7_gram10
private theorem box27689_7_gram8_checked : box27689_7_gram8.checkToFrom row27689Orientation.signs (fun _ => false) box27689_7_gram7_left = true :=
  Tree.checkToFrom_split_eq box27689_7_gram8_run box27689_7_gram8_left_eq box27689_7_gram8_right_eq box27689_7_gram9_checked box27689_7_gram10_checked

private def box27689_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_7_gram7_right.bind (run row27689Orientation.signs 3 0x435195415471))).map Grid.toRows)
private def box27689_7_gram11_run0 : Option (Grid 12) := box27689_7_gram11_run0Rows.map Grid.ofRows
private theorem box27689_7_gram11_run0_eq : (box27689_7_gram7_right.bind (run row27689Orientation.signs 3 0x435195415471)) = box27689_7_gram11_run0 := by decide +kernel

private theorem box27689_7_gram11_run : box27689_7_gram7_right.bind (run row27689Orientation.signs 3 0x435195415471) = box27689_7_gram11_run0 :=
  box27689_7_gram11_run0_eq

private def box27689_7_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_7_gram11_run0 0 0 3 7 (48187109742757) false).map Grid.toRows)
private def box27689_7_gram11_left : Option (Grid 12) := box27689_7_gram11_leftRows.map Grid.ofRows
private theorem box27689_7_gram11_left_eq : splitChild? row27689Orientation.signs box27689_7_gram11_run0 0 0 3 7 (48187109742757) false = box27689_7_gram11_left := by decide +kernel

private def box27689_7_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_7_gram11_run0 0 0 3 7 (48187109742757) true).map Grid.toRows)
private def box27689_7_gram11_right : Option (Grid 12) := box27689_7_gram11_rightRows.map Grid.ofRows
private theorem box27689_7_gram11_right_eq : splitChild? row27689Orientation.signs box27689_7_gram11_run0 0 0 3 7 (48187109742757) true = box27689_7_gram11_right := by decide +kernel

private def box27689_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_7_gram11_left.bind (run row27689Orientation.signs 29 0xb17475a3b083b490a3b8b394b083ba7390434031b49043b9b387b083b781b394b174b193b4909140b0839043403143b9b387b493807343717031))).map Grid.toRows)
private def box27689_7_gram12_run0 : Option (Grid 12) := box27689_7_gram12_run0Rows.map Grid.ofRows
private theorem box27689_7_gram12_run0_eq : (box27689_7_gram11_left.bind (run row27689Orientation.signs 29 0xb17475a3b083b490a3b8b394b083ba7390434031b49043b9b387b083b781b394b174b193b4909140b0839043403143b9b387b493807343717031)) = box27689_7_gram12_run0 := by decide +kernel

private theorem box27689_7_gram12_run : box27689_7_gram11_left.bind (run row27689Orientation.signs 29 0xb17475a3b083b490a3b8b394b083ba7390434031b49043b9b387b083b781b394b174b193b4909140b0839043403143b9b387b493807343717031) = box27689_7_gram12_run0 :=
  box27689_7_gram12_run0_eq

private def box27689_7_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_7_gram12_run0 0 0 1 7 (-79145591760654) false).map Grid.toRows)
private def box27689_7_gram12_left : Option (Grid 12) := box27689_7_gram12_leftRows.map Grid.ofRows
private theorem box27689_7_gram12_left_eq : splitChild? row27689Orientation.signs box27689_7_gram12_run0 0 0 1 7 (-79145591760654) false = box27689_7_gram12_left := by decide +kernel

private def box27689_7_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_7_gram12_run0 0 0 1 7 (-79145591760654) true).map Grid.toRows)
private def box27689_7_gram12_right : Option (Grid 12) := box27689_7_gram12_rightRows.map Grid.ofRows
private theorem box27689_7_gram12_right_eq : splitChild? row27689Orientation.signs box27689_7_gram12_run0 0 0 1 7 (-79145591760654) true = box27689_7_gram12_right := by decide +kernel

private def box27689_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_7_gram12_left.bind (run row27689Orientation.signs 27 0x52b6b265b2735273b571b341734153415431b490327043b9b387b18752b6b174b07475a39043b781b57154715371437173417031b490))).map Grid.toRows)
private def box27689_7_gram13_run0 : Option (Grid 12) := box27689_7_gram13_run0Rows.map Grid.ofRows
private theorem box27689_7_gram13_run0_eq : (box27689_7_gram12_left.bind (run row27689Orientation.signs 27 0x52b6b265b2735273b571b341734153415431b490327043b9b387b18752b6b174b07475a39043b781b57154715371437173417031b490)) = box27689_7_gram13_run0 := by decide +kernel

private theorem box27689_7_gram13_run : box27689_7_gram12_left.bind (run row27689Orientation.signs 27 0x52b6b265b2735273b571b341734153415431b490327043b9b387b18752b6b174b07475a39043b781b57154715371437173417031b490) = box27689_7_gram13_run0 :=
  box27689_7_gram13_run0_eq

def box27689_7_gram13 : Tree 12 := .close 27 0x52b6b265b2735273b571b341734153415431b490327043b9b387b18752b6b174b07475a39043b781b57154715371437173417031b490
private theorem box27689_7_gram13_checked : box27689_7_gram13.checkToFrom row27689Orientation.signs (fun _ => false) box27689_7_gram12_left = true :=
  Tree.checkToFrom_close_eq box27689_7_gram13_run (by decide +kernel)

private def box27689_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_7_gram12_right.bind (run row27689Orientation.signs 10 0x52b6b2735273b57173413270b394537143717031))).map Grid.toRows)
private def box27689_7_gram14_run0 : Option (Grid 12) := box27689_7_gram14_run0Rows.map Grid.ofRows
private theorem box27689_7_gram14_run0_eq : (box27689_7_gram12_right.bind (run row27689Orientation.signs 10 0x52b6b2735273b57173413270b394537143717031)) = box27689_7_gram14_run0 := by decide +kernel

private theorem box27689_7_gram14_run : box27689_7_gram12_right.bind (run row27689Orientation.signs 10 0x52b6b2735273b57173413270b394537143717031) = box27689_7_gram14_run0 :=
  box27689_7_gram14_run0_eq

def box27689_7_gram14 : Tree 12 := .close 10 0x52b6b2735273b57173413270b394537143717031
private theorem box27689_7_gram14_checked : box27689_7_gram14.checkToFrom row27689Orientation.signs (fun _ => false) box27689_7_gram12_right = true :=
  Tree.checkToFrom_close_eq box27689_7_gram14_run (by decide +kernel)

def box27689_7_gram12 : Tree 12 := .split 29 0xb17475a3b083b490a3b8b394b083ba7390434031b49043b9b387b083b781b394b174b193b4909140b0839043403143b9b387b493807343717031 1 7 (-79145591760654) box27689_7_gram13 box27689_7_gram14
private theorem box27689_7_gram12_checked : box27689_7_gram12.checkToFrom row27689Orientation.signs (fun _ => false) box27689_7_gram11_left = true :=
  Tree.checkToFrom_split_eq box27689_7_gram12_run box27689_7_gram12_left_eq box27689_7_gram12_right_eq box27689_7_gram13_checked box27689_7_gram14_checked

private def box27689_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_7_gram11_right.bind (run row27689Orientation.signs 2 0xb387a387))).map Grid.toRows)
private def box27689_7_gram15_run0 : Option (Grid 12) := box27689_7_gram15_run0Rows.map Grid.ofRows
private theorem box27689_7_gram15_run0_eq : (box27689_7_gram11_right.bind (run row27689Orientation.signs 2 0xb387a387)) = box27689_7_gram15_run0 := by decide +kernel

private theorem box27689_7_gram15_run : box27689_7_gram11_right.bind (run row27689Orientation.signs 2 0xb387a387) = box27689_7_gram15_run0 :=
  box27689_7_gram15_run0_eq

private def box27689_7_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_7_gram15_run0 0 0 1 7 (-79145591760654) false).map Grid.toRows)
private def box27689_7_gram15_left : Option (Grid 12) := box27689_7_gram15_leftRows.map Grid.ofRows
private theorem box27689_7_gram15_left_eq : splitChild? row27689Orientation.signs box27689_7_gram15_run0 0 0 1 7 (-79145591760654) false = box27689_7_gram15_left := by decide +kernel

private def box27689_7_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_7_gram15_run0 0 0 1 7 (-79145591760654) true).map Grid.toRows)
private def box27689_7_gram15_right : Option (Grid 12) := box27689_7_gram15_rightRows.map Grid.ofRows
private theorem box27689_7_gram15_right_eq : splitChild? row27689Orientation.signs box27689_7_gram15_run0 0 0 1 7 (-79145591760654) true = box27689_7_gram15_right := by decide +kernel

private def box27689_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_7_gram15_left.bind (run row27689Orientation.signs 9 0x8571a471b187a18797b475a3507386717031))).map Grid.toRows)
private def box27689_7_gram16_run0 : Option (Grid 12) := box27689_7_gram16_run0Rows.map Grid.ofRows
private theorem box27689_7_gram16_run0_eq : (box27689_7_gram15_left.bind (run row27689Orientation.signs 9 0x8571a471b187a18797b475a3507386717031)) = box27689_7_gram16_run0 := by decide +kernel

private theorem box27689_7_gram16_run : box27689_7_gram15_left.bind (run row27689Orientation.signs 9 0x8571a471b187a18797b475a3507386717031) = box27689_7_gram16_run0 :=
  box27689_7_gram16_run0_eq

private def box27689_7_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_7_gram16_run0 0 0 3 7 (59512556932130) false).map Grid.toRows)
private def box27689_7_gram16_left : Option (Grid 12) := box27689_7_gram16_leftRows.map Grid.ofRows
private theorem box27689_7_gram16_left_eq : splitChild? row27689Orientation.signs box27689_7_gram16_run0 0 0 3 7 (59512556932130) false = box27689_7_gram16_left := by decide +kernel

private def box27689_7_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_7_gram16_run0 0 0 3 7 (59512556932130) true).map Grid.toRows)
private def box27689_7_gram16_right : Option (Grid 12) := box27689_7_gram16_rightRows.map Grid.ofRows
private theorem box27689_7_gram16_right_eq : splitChild? row27689Orientation.signs box27689_7_gram16_run0 0 0 3 7 (59512556932130) true = box27689_7_gram16_right := by decide +kernel

private def box27689_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_7_gram16_left.bind (run row27689Orientation.signs 29 0x21b66175b174b493b27376b26152b781b39752b6b265b574b17452735471b490974075a3b083217353714031327043a7b387a387807343717031))).map Grid.toRows)
private def box27689_7_gram17_run0 : Option (Grid 12) := box27689_7_gram17_run0Rows.map Grid.ofRows
private theorem box27689_7_gram17_run0_eq : (box27689_7_gram16_left.bind (run row27689Orientation.signs 29 0x21b66175b174b493b27376b26152b781b39752b6b265b574b17452735471b490974075a3b083217353714031327043a7b387a387807343717031)) = box27689_7_gram17_run0 := by decide +kernel

private theorem box27689_7_gram17_run : box27689_7_gram16_left.bind (run row27689Orientation.signs 29 0x21b66175b174b493b27376b26152b781b39752b6b265b574b17452735471b490974075a3b083217353714031327043a7b387a387807343717031) = box27689_7_gram17_run0 :=
  box27689_7_gram17_run0_eq

def box27689_7_gram17 : Tree 12 := .close 29 0x21b66175b174b493b27376b26152b781b39752b6b265b574b17452735471b490974075a3b083217353714031327043a7b387a387807343717031
private theorem box27689_7_gram17_checked : box27689_7_gram17.checkToFrom row27689Orientation.signs (fun _ => false) box27689_7_gram16_left = true :=
  Tree.checkToFrom_close_eq box27689_7_gram17_run (by decide +kernel)

private def box27689_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_7_gram16_right.bind (run row27689Orientation.signs 32 0x76537632327063b9b3979675b375637596715371705150317621974095406185618475a3b573217385718471537170515431503140313270a387648575a385738173954391436372547153714371753170313270))).map Grid.toRows)
private def box27689_7_gram18_run0 : Option (Grid 12) := box27689_7_gram18_run0Rows.map Grid.ofRows
private theorem box27689_7_gram18_run0_eq : (box27689_7_gram16_right.bind (run row27689Orientation.signs 32 0x76537632327063b9b3979675b375637596715371705150317621974095406185618475a3b573217385718471537170515431503140313270a387648575a385738173954391436372547153714371753170313270)) = box27689_7_gram18_run0 := by decide +kernel

private def box27689_7_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_7_gram18_run0.bind (run row27689Orientation.signs 10 0x76537632327063b9b3979675b375637596715371))).map Grid.toRows)
private def box27689_7_gram18_run32 : Option (Grid 12) := box27689_7_gram18_run32Rows.map Grid.ofRows
private theorem box27689_7_gram18_run32_eq : (box27689_7_gram18_run0.bind (run row27689Orientation.signs 10 0x76537632327063b9b3979675b375637596715371)) = box27689_7_gram18_run32 := by decide +kernel

private theorem box27689_7_gram18_run : box27689_7_gram16_right.bind (run row27689Orientation.signs 42 0x76537632327063b9b3979675b375637596715371705150317621974095406185618475a3b573217385718471537170515431503140313270a387648575a385738173954391436372547153714371753170313270) = box27689_7_gram18_run32 :=
  run_from_eq row27689Orientation.signs 32 10 0x76537632327063b9b3979675b375637596715371705150317621974095406185618475a3b573217385718471537170515431503140313270a387648575a385738173954391436372547153714371753170313270 box27689_7_gram18_run0_eq (box27689_7_gram18_run32_eq)

def box27689_7_gram18 : Tree 12 := .close 42 0x76537632327063b9b3979675b375637596715371705150317621974095406185618475a3b573217385718471537170515431503140313270a387648575a385738173954391436372547153714371753170313270
private theorem box27689_7_gram18_checked : box27689_7_gram18.checkToFrom row27689Orientation.signs (fun _ => false) box27689_7_gram16_right = true :=
  Tree.checkToFrom_close_eq box27689_7_gram18_run (by decide +kernel)

def box27689_7_gram16 : Tree 12 := .split 9 0x8571a471b187a18797b475a3507386717031 3 7 (59512556932130) box27689_7_gram17 box27689_7_gram18
private theorem box27689_7_gram16_checked : box27689_7_gram16.checkToFrom row27689Orientation.signs (fun _ => false) box27689_7_gram15_left = true :=
  Tree.checkToFrom_split_eq box27689_7_gram16_run box27689_7_gram16_left_eq box27689_7_gram16_right_eq box27689_7_gram17_checked box27689_7_gram18_checked

private def box27689_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_7_gram15_right.bind (run row27689Orientation.signs 6 0x914097b475a3403143717031))).map Grid.toRows)
private def box27689_7_gram19_run0 : Option (Grid 12) := box27689_7_gram19_run0Rows.map Grid.ofRows
private theorem box27689_7_gram19_run0_eq : (box27689_7_gram15_right.bind (run row27689Orientation.signs 6 0x914097b475a3403143717031)) = box27689_7_gram19_run0 := by decide +kernel

private theorem box27689_7_gram19_run : box27689_7_gram15_right.bind (run row27689Orientation.signs 6 0x914097b475a3403143717031) = box27689_7_gram19_run0 :=
  box27689_7_gram19_run0_eq

private def box27689_7_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_7_gram19_run0 0 0 3 7 (59512556932130) false).map Grid.toRows)
private def box27689_7_gram19_left : Option (Grid 12) := box27689_7_gram19_leftRows.map Grid.ofRows
private theorem box27689_7_gram19_left_eq : splitChild? row27689Orientation.signs box27689_7_gram19_run0 0 0 3 7 (59512556932130) false = box27689_7_gram19_left := by decide +kernel

private def box27689_7_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_7_gram19_run0 0 0 3 7 (59512556932130) true).map Grid.toRows)
private def box27689_7_gram19_right : Option (Grid 12) := box27689_7_gram19_rightRows.map Grid.ofRows
private theorem box27689_7_gram19_right_eq : splitChild? row27689Orientation.signs box27689_7_gram19_run0 0 0 3 7 (59512556932130) true = box27689_7_gram19_right := by decide +kernel

private def box27689_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_7_gram19_left.bind (run row27689Orientation.signs 32 0xb1626152b27121b752b621a5b265b574b1745273b56275325471b49052b675a352a3b083b273a273a1732173b571537140313270b387a387b17575a3b19380739143537143717031))).map Grid.toRows)
private def box27689_7_gram20_run0 : Option (Grid 12) := box27689_7_gram20_run0Rows.map Grid.ofRows
private theorem box27689_7_gram20_run0_eq : (box27689_7_gram19_left.bind (run row27689Orientation.signs 32 0xb1626152b27121b752b621a5b265b574b1745273b56275325471b49052b675a352a3b083b273a273a1732173b571537140313270b387a387b17575a3b19380739143537143717031)) = box27689_7_gram20_run0 := by decide +kernel

private def box27689_7_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_7_gram20_run0.bind (run row27689Orientation.signs 4 0xb1626152b27121b7))).map Grid.toRows)
private def box27689_7_gram20_run32 : Option (Grid 12) := box27689_7_gram20_run32Rows.map Grid.ofRows
private theorem box27689_7_gram20_run32_eq : (box27689_7_gram20_run0.bind (run row27689Orientation.signs 4 0xb1626152b27121b7)) = box27689_7_gram20_run32 := by decide +kernel

private theorem box27689_7_gram20_run : box27689_7_gram19_left.bind (run row27689Orientation.signs 36 0xb1626152b27121b752b621a5b265b574b1745273b56275325471b49052b675a352a3b083b273a273a1732173b571537140313270b387a387b17575a3b19380739143537143717031) = box27689_7_gram20_run32 :=
  run_from_eq row27689Orientation.signs 32 4 0xb1626152b27121b752b621a5b265b574b1745273b56275325471b49052b675a352a3b083b273a273a1732173b571537140313270b387a387b17575a3b19380739143537143717031 box27689_7_gram20_run0_eq (box27689_7_gram20_run32_eq)

def box27689_7_gram20 : Tree 12 := .close 36 0xb1626152b27121b752b621a5b265b574b1745273b56275325471b49052b675a352a3b083b273a273a1732173b571537140313270b387a387b17575a3b19380739143537143717031
private theorem box27689_7_gram20_checked : box27689_7_gram20.checkToFrom row27689Orientation.signs (fun _ => false) box27689_7_gram19_left = true :=
  Tree.checkToFrom_close_eq box27689_7_gram20_run (by decide +kernel)

private def box27689_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_7_gram19_right.bind (run row27689Orientation.signs 32 0x81b6b1756175b174b562763286b176b1b2818621b49063b9b17696756375b1756175b0729671957176216175b26575a3b193b083b5735273954376b25471537152b661a575a3b573b273827321735371403132709740b387a387a18775a381738073914363725371437170313270))).map Grid.toRows)
private def box27689_7_gram21_run0 : Option (Grid 12) := box27689_7_gram21_run0Rows.map Grid.ofRows
private theorem box27689_7_gram21_run0_eq : (box27689_7_gram19_right.bind (run row27689Orientation.signs 32 0x81b6b1756175b174b562763286b176b1b2818621b49063b9b17696756375b1756175b0729671957176216175b26575a3b193b083b5735273954376b25471537152b661a575a3b573b273827321735371403132709740b387a387a18775a381738073914363725371437170313270)) = box27689_7_gram21_run0 := by decide +kernel

private def box27689_7_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_7_gram21_run0.bind (run row27689Orientation.signs 23 0x81b6b1756175b174b562763286b176b1b2818621b49063b9b17696756375b1756175b0729671957176216175b265))).map Grid.toRows)
private def box27689_7_gram21_run32 : Option (Grid 12) := box27689_7_gram21_run32Rows.map Grid.ofRows
private theorem box27689_7_gram21_run32_eq : (box27689_7_gram21_run0.bind (run row27689Orientation.signs 23 0x81b6b1756175b174b562763286b176b1b2818621b49063b9b17696756375b1756175b0729671957176216175b265)) = box27689_7_gram21_run32 := by decide +kernel

private theorem box27689_7_gram21_run : box27689_7_gram19_right.bind (run row27689Orientation.signs 55 0x81b6b1756175b174b562763286b176b1b2818621b49063b9b17696756375b1756175b0729671957176216175b26575a3b193b083b5735273954376b25471537152b661a575a3b573b273827321735371403132709740b387a387a18775a381738073914363725371437170313270) = box27689_7_gram21_run32 :=
  run_from_eq row27689Orientation.signs 32 23 0x81b6b1756175b174b562763286b176b1b2818621b49063b9b17696756375b1756175b0729671957176216175b26575a3b193b083b5735273954376b25471537152b661a575a3b573b273827321735371403132709740b387a387a18775a381738073914363725371437170313270 box27689_7_gram21_run0_eq (box27689_7_gram21_run32_eq)

def box27689_7_gram21 : Tree 12 := .close 55 0x81b6b1756175b174b562763286b176b1b2818621b49063b9b17696756375b1756175b0729671957176216175b26575a3b193b083b5735273954376b25471537152b661a575a3b573b273827321735371403132709740b387a387a18775a381738073914363725371437170313270
private theorem box27689_7_gram21_checked : box27689_7_gram21.checkToFrom row27689Orientation.signs (fun _ => false) box27689_7_gram19_right = true :=
  Tree.checkToFrom_close_eq box27689_7_gram21_run (by decide +kernel)

def box27689_7_gram19 : Tree 12 := .split 6 0x914097b475a3403143717031 3 7 (59512556932130) box27689_7_gram20 box27689_7_gram21
private theorem box27689_7_gram19_checked : box27689_7_gram19.checkToFrom row27689Orientation.signs (fun _ => false) box27689_7_gram15_right = true :=
  Tree.checkToFrom_split_eq box27689_7_gram19_run box27689_7_gram19_left_eq box27689_7_gram19_right_eq box27689_7_gram20_checked box27689_7_gram21_checked

def box27689_7_gram15 : Tree 12 := .split 2 0xb387a387 1 7 (-79145591760654) box27689_7_gram16 box27689_7_gram19
private theorem box27689_7_gram15_checked : box27689_7_gram15.checkToFrom row27689Orientation.signs (fun _ => false) box27689_7_gram11_right = true :=
  Tree.checkToFrom_split_eq box27689_7_gram15_run box27689_7_gram15_left_eq box27689_7_gram15_right_eq box27689_7_gram16_checked box27689_7_gram19_checked

def box27689_7_gram11 : Tree 12 := .split 3 0x435195415471 3 7 (48187109742757) box27689_7_gram12 box27689_7_gram15
private theorem box27689_7_gram11_checked : box27689_7_gram11.checkToFrom row27689Orientation.signs (fun _ => false) box27689_7_gram7_right = true :=
  Tree.checkToFrom_split_eq box27689_7_gram11_run box27689_7_gram11_left_eq box27689_7_gram11_right_eq box27689_7_gram12_checked box27689_7_gram15_checked

def box27689_7_gram7 : Tree 12 := .split 2 0xb37575a3 1 7 (-90745389818229) box27689_7_gram8 box27689_7_gram11
private theorem box27689_7_gram7_checked : box27689_7_gram7.checkToFrom row27689Orientation.signs (fun _ => false) box27689_7_gram6_left = true :=
  Tree.checkToFrom_split_eq box27689_7_gram7_run box27689_7_gram7_left_eq box27689_7_gram7_right_eq box27689_7_gram8_checked box27689_7_gram11_checked

private def box27689_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_7_gram6_right.bind (run row27689Orientation.signs 1 0xa387))).map Grid.toRows)
private def box27689_7_gram22_run0 : Option (Grid 12) := box27689_7_gram22_run0Rows.map Grid.ofRows
private theorem box27689_7_gram22_run0_eq : (box27689_7_gram6_right.bind (run row27689Orientation.signs 1 0xa387)) = box27689_7_gram22_run0 := by decide +kernel

private theorem box27689_7_gram22_run : box27689_7_gram6_right.bind (run row27689Orientation.signs 1 0xa387) = box27689_7_gram22_run0 :=
  box27689_7_gram22_run0_eq

private def box27689_7_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_7_gram22_run0 0 0 1 7 (-90745389818229) false).map Grid.toRows)
private def box27689_7_gram22_left : Option (Grid 12) := box27689_7_gram22_leftRows.map Grid.ofRows
private theorem box27689_7_gram22_left_eq : splitChild? row27689Orientation.signs box27689_7_gram22_run0 0 0 1 7 (-90745389818229) false = box27689_7_gram22_left := by decide +kernel

private def box27689_7_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_7_gram22_run0 0 0 1 7 (-90745389818229) true).map Grid.toRows)
private def box27689_7_gram22_right : Option (Grid 12) := box27689_7_gram22_rightRows.map Grid.ofRows
private theorem box27689_7_gram22_right_eq : splitChild? row27689Orientation.signs box27689_7_gram22_run0 0 0 1 7 (-90745389818229) true = box27689_7_gram22_right := by decide +kernel

private def box27689_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_7_gram22_left.bind (run row27689Orientation.signs 5 0xa37575a375a885a77531))).map Grid.toRows)
private def box27689_7_gram23_run0 : Option (Grid 12) := box27689_7_gram23_run0Rows.map Grid.ofRows
private theorem box27689_7_gram23_run0_eq : (box27689_7_gram22_left.bind (run row27689Orientation.signs 5 0xa37575a375a885a77531)) = box27689_7_gram23_run0 := by decide +kernel

private theorem box27689_7_gram23_run : box27689_7_gram22_left.bind (run row27689Orientation.signs 5 0xa37575a375a885a77531) = box27689_7_gram23_run0 :=
  box27689_7_gram23_run0_eq

def box27689_7_gram23 : Tree 12 := .close 5 0xa37575a375a885a77531
private theorem box27689_7_gram23_checked : box27689_7_gram23.checkToFrom row27689Orientation.signs (fun _ => false) box27689_7_gram22_left = true :=
  Tree.checkToFrom_close_eq box27689_7_gram23_run (by decide +kernel)

private def box27689_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_7_gram22_right.bind (run row27689Orientation.signs 2 0x75a1a187))).map Grid.toRows)
private def box27689_7_gram24_run0 : Option (Grid 12) := box27689_7_gram24_run0Rows.map Grid.ofRows
private theorem box27689_7_gram24_run0_eq : (box27689_7_gram22_right.bind (run row27689Orientation.signs 2 0x75a1a187)) = box27689_7_gram24_run0 := by decide +kernel

private theorem box27689_7_gram24_run : box27689_7_gram22_right.bind (run row27689Orientation.signs 2 0x75a1a187) = box27689_7_gram24_run0 :=
  box27689_7_gram24_run0_eq

private def box27689_7_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_7_gram24_run0 0 0 3 7 (93488898500248) false).map Grid.toRows)
private def box27689_7_gram24_left : Option (Grid 12) := box27689_7_gram24_leftRows.map Grid.ofRows
private theorem box27689_7_gram24_left_eq : splitChild? row27689Orientation.signs box27689_7_gram24_run0 0 0 3 7 (93488898500248) false = box27689_7_gram24_left := by decide +kernel

private def box27689_7_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_7_gram24_run0 0 0 3 7 (93488898500248) true).map Grid.toRows)
private def box27689_7_gram24_right : Option (Grid 12) := box27689_7_gram24_rightRows.map Grid.ofRows
private theorem box27689_7_gram24_right_eq : splitChild? row27689Orientation.signs box27689_7_gram24_run0 0 0 3 7 (93488898500248) true = box27689_7_gram24_right := by decide +kernel

private def box27689_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_7_gram24_left.bind (run row27689Orientation.signs 5 0xa38795745073547175a3))).map Grid.toRows)
private def box27689_7_gram25_run0 : Option (Grid 12) := box27689_7_gram25_run0Rows.map Grid.ofRows
private theorem box27689_7_gram25_run0_eq : (box27689_7_gram24_left.bind (run row27689Orientation.signs 5 0xa38795745073547175a3)) = box27689_7_gram25_run0 := by decide +kernel

private theorem box27689_7_gram25_run : box27689_7_gram24_left.bind (run row27689Orientation.signs 5 0xa38795745073547175a3) = box27689_7_gram25_run0 :=
  box27689_7_gram25_run0_eq

private def box27689_7_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_7_gram25_run0 0 0 1 7 (-79145591760654) false).map Grid.toRows)
private def box27689_7_gram25_left : Option (Grid 12) := box27689_7_gram25_leftRows.map Grid.ofRows
private theorem box27689_7_gram25_left_eq : splitChild? row27689Orientation.signs box27689_7_gram25_run0 0 0 1 7 (-79145591760654) false = box27689_7_gram25_left := by decide +kernel

private def box27689_7_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_7_gram25_run0 0 0 1 7 (-79145591760654) true).map Grid.toRows)
private def box27689_7_gram25_right : Option (Grid 12) := box27689_7_gram25_rightRows.map Grid.ofRows
private theorem box27689_7_gram25_right_eq : splitChild? row27689Orientation.signs box27689_7_gram25_run0 0 0 1 7 (-79145591760654) true = box27689_7_gram25_right := by decide +kernel

private def box27689_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_7_gram25_left.bind (run row27689Orientation.signs 3 0xa37575a37531))).map Grid.toRows)
private def box27689_7_gram26_run0 : Option (Grid 12) := box27689_7_gram26_run0Rows.map Grid.ofRows
private theorem box27689_7_gram26_run0_eq : (box27689_7_gram25_left.bind (run row27689Orientation.signs 3 0xa37575a37531)) = box27689_7_gram26_run0 := by decide +kernel

private theorem box27689_7_gram26_run : box27689_7_gram25_left.bind (run row27689Orientation.signs 3 0xa37575a37531) = box27689_7_gram26_run0 :=
  box27689_7_gram26_run0_eq

def box27689_7_gram26 : Tree 12 := .close 3 0xa37575a37531
private theorem box27689_7_gram26_checked : box27689_7_gram26.checkToFrom row27689Orientation.signs (fun _ => false) box27689_7_gram25_left = true :=
  Tree.checkToFrom_close_eq box27689_7_gram26_run (by decide +kernel)

private def box27689_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_7_gram25_right.bind (run row27689Orientation.signs 32 0xa387648575a38573857154715371735184a7a38775a3a453a471537173514351705170315031a387a18775a3547153717351a38775a3817353717351a38775a353717351a38775a35371735175a35371543175a3867153714371))).map Grid.toRows)
private def box27689_7_gram27_run0 : Option (Grid 12) := box27689_7_gram27_run0Rows.map Grid.ofRows
private theorem box27689_7_gram27_run0_eq : (box27689_7_gram25_right.bind (run row27689Orientation.signs 32 0xa387648575a38573857154715371735184a7a38775a3a453a471537173514351705170315031a387a18775a3547153717351a38775a3817353717351a38775a353717351a38775a35371735175a35371543175a3867153714371)) = box27689_7_gram27_run0 := by decide +kernel

private def box27689_7_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_7_gram27_run0.bind (run row27689Orientation.signs 13 0xa387648575a38573857154715371735184a7a38775a3a453a471))).map Grid.toRows)
private def box27689_7_gram27_run32 : Option (Grid 12) := box27689_7_gram27_run32Rows.map Grid.ofRows
private theorem box27689_7_gram27_run32_eq : (box27689_7_gram27_run0.bind (run row27689Orientation.signs 13 0xa387648575a38573857154715371735184a7a38775a3a453a471)) = box27689_7_gram27_run32 := by decide +kernel

private theorem box27689_7_gram27_run : box27689_7_gram25_right.bind (run row27689Orientation.signs 45 0xa387648575a38573857154715371735184a7a38775a3a453a471537173514351705170315031a387a18775a3547153717351a38775a3817353717351a38775a353717351a38775a35371735175a35371543175a3867153714371) = box27689_7_gram27_run32 :=
  run_from_eq row27689Orientation.signs 32 13 0xa387648575a38573857154715371735184a7a38775a3a453a471537173514351705170315031a387a18775a3547153717351a38775a3817353717351a38775a353717351a38775a35371735175a35371543175a3867153714371 box27689_7_gram27_run0_eq (box27689_7_gram27_run32_eq)

private def box27689_7_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_7_gram27_run32 0 0 3 7 (81439498046234) false).map Grid.toRows)
private def box27689_7_gram27_left : Option (Grid 12) := box27689_7_gram27_leftRows.map Grid.ofRows
private theorem box27689_7_gram27_left_eq : splitChild? row27689Orientation.signs box27689_7_gram27_run32 0 0 3 7 (81439498046234) false = box27689_7_gram27_left := by decide +kernel

private def box27689_7_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_7_gram27_run32 0 0 3 7 (81439498046234) true).map Grid.toRows)
private def box27689_7_gram27_right : Option (Grid 12) := box27689_7_gram27_rightRows.map Grid.ofRows
private theorem box27689_7_gram27_right_eq : splitChild? row27689Orientation.signs box27689_7_gram27_run32 0 0 3 7 (81439498046234) true = box27689_7_gram27_right := by decide +kernel

private def box27689_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_7_gram27_left.bind (run row27689Orientation.signs 25 0x85b995b8b57675a3b57385739543857154715371762121809840a3876175618475a398738273807353714371703140313270))).map Grid.toRows)
private def box27689_7_gram28_run0 : Option (Grid 12) := box27689_7_gram28_run0Rows.map Grid.ofRows
private theorem box27689_7_gram28_run0_eq : (box27689_7_gram27_left.bind (run row27689Orientation.signs 25 0x85b995b8b57675a3b57385739543857154715371762121809840a3876175618475a398738273807353714371703140313270)) = box27689_7_gram28_run0 := by decide +kernel

private theorem box27689_7_gram28_run : box27689_7_gram27_left.bind (run row27689Orientation.signs 25 0x85b995b8b57675a3b57385739543857154715371762121809840a3876175618475a398738273807353714371703140313270) = box27689_7_gram28_run0 :=
  box27689_7_gram28_run0_eq

def box27689_7_gram28 : Tree 12 := .close 25 0x85b995b8b57675a3b57385739543857154715371762121809840a3876175618475a398738273807353714371703140313270
private theorem box27689_7_gram28_checked : box27689_7_gram28.checkToFrom row27689Orientation.signs (fun _ => false) box27689_7_gram27_left = true :=
  Tree.checkToFrom_close_eq box27689_7_gram28_run (by decide +kernel)

private def box27689_7_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_7_gram27_right.bind (run row27689Orientation.signs 4 0xa37575a353717531))).map Grid.toRows)
private def box27689_7_gram29_run0 : Option (Grid 12) := box27689_7_gram29_run0Rows.map Grid.ofRows
private theorem box27689_7_gram29_run0_eq : (box27689_7_gram27_right.bind (run row27689Orientation.signs 4 0xa37575a353717531)) = box27689_7_gram29_run0 := by decide +kernel

private theorem box27689_7_gram29_run : box27689_7_gram27_right.bind (run row27689Orientation.signs 4 0xa37575a353717531) = box27689_7_gram29_run0 :=
  box27689_7_gram29_run0_eq

def box27689_7_gram29 : Tree 12 := .close 4 0xa37575a353717531
private theorem box27689_7_gram29_checked : box27689_7_gram29.checkToFrom row27689Orientation.signs (fun _ => false) box27689_7_gram27_right = true :=
  Tree.checkToFrom_close_eq box27689_7_gram29_run (by decide +kernel)

def box27689_7_gram27 : Tree 12 := .split 45 0xa387648575a38573857154715371735184a7a38775a3a453a471537173514351705170315031a387a18775a3547153717351a38775a3817353717351a38775a353717351a38775a35371735175a35371543175a3867153714371 3 7 (81439498046234) box27689_7_gram28 box27689_7_gram29
private theorem box27689_7_gram27_checked : box27689_7_gram27.checkToFrom row27689Orientation.signs (fun _ => false) box27689_7_gram25_right = true :=
  Tree.checkToFrom_split_eq box27689_7_gram27_run box27689_7_gram27_left_eq box27689_7_gram27_right_eq box27689_7_gram28_checked box27689_7_gram29_checked

def box27689_7_gram25 : Tree 12 := .split 5 0xa38795745073547175a3 1 7 (-79145591760654) box27689_7_gram26 box27689_7_gram27
private theorem box27689_7_gram25_checked : box27689_7_gram25.checkToFrom row27689Orientation.signs (fun _ => false) box27689_7_gram24_left = true :=
  Tree.checkToFrom_split_eq box27689_7_gram25_run box27689_7_gram25_left_eq box27689_7_gram25_right_eq box27689_7_gram26_checked box27689_7_gram27_checked

private def box27689_7_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_7_gram24_right.bind (run row27689Orientation.signs 4 0xa37575a3a3877531))).map Grid.toRows)
private def box27689_7_gram30_run0 : Option (Grid 12) := box27689_7_gram30_run0Rows.map Grid.ofRows
private theorem box27689_7_gram30_run0_eq : (box27689_7_gram24_right.bind (run row27689Orientation.signs 4 0xa37575a3a3877531)) = box27689_7_gram30_run0 := by decide +kernel

private theorem box27689_7_gram30_run : box27689_7_gram24_right.bind (run row27689Orientation.signs 4 0xa37575a3a3877531) = box27689_7_gram30_run0 :=
  box27689_7_gram30_run0_eq

def box27689_7_gram30 : Tree 12 := .close 4 0xa37575a3a3877531
private theorem box27689_7_gram30_checked : box27689_7_gram30.checkToFrom row27689Orientation.signs (fun _ => false) box27689_7_gram24_right = true :=
  Tree.checkToFrom_close_eq box27689_7_gram30_run (by decide +kernel)

def box27689_7_gram24 : Tree 12 := .split 2 0x75a1a187 3 7 (93488898500248) box27689_7_gram25 box27689_7_gram30
private theorem box27689_7_gram24_checked : box27689_7_gram24.checkToFrom row27689Orientation.signs (fun _ => false) box27689_7_gram22_right = true :=
  Tree.checkToFrom_split_eq box27689_7_gram24_run box27689_7_gram24_left_eq box27689_7_gram24_right_eq box27689_7_gram25_checked box27689_7_gram30_checked

def box27689_7_gram22 : Tree 12 := .split 1 0xa387 1 7 (-90745389818229) box27689_7_gram23 box27689_7_gram24
private theorem box27689_7_gram22_checked : box27689_7_gram22.checkToFrom row27689Orientation.signs (fun _ => false) box27689_7_gram6_right = true :=
  Tree.checkToFrom_split_eq box27689_7_gram22_run box27689_7_gram22_left_eq box27689_7_gram22_right_eq box27689_7_gram23_checked box27689_7_gram24_checked

def box27689_7_gram6 : Tree 12 := .split 1 0x8271 3 7 (70838004121503) box27689_7_gram7 box27689_7_gram22
theorem box27689_7_gram6_checked : box27689_7_gram6.checkToFrom row27689Orientation.signs (fun _ => false) box27689_7_gram5_left = true :=
  Tree.checkToFrom_split_eq box27689_7_gram6_run box27689_7_gram6_left_eq box27689_7_gram6_right_eq box27689_7_gram7_checked box27689_7_gram22_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
