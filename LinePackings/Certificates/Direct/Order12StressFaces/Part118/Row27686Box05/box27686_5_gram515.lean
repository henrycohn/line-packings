module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.Bounds

/-! # Gram checks for row 27686 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_5_gram515_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram497_right.bind (run row27686Orientation.signs 4 0xa287849382734371))).map Grid.toRows)
private def box27686_5_gram515_run0 : Option (Grid 12) := box27686_5_gram515_run0Rows.map Grid.ofRows
private theorem box27686_5_gram515_run0_eq : (box27686_5_gram497_right.bind (run row27686Orientation.signs 4 0xa287849382734371)) = box27686_5_gram515_run0 := by decide +kernel

private theorem box27686_5_gram515_run : box27686_5_gram497_right.bind (run row27686Orientation.signs 4 0xa287849382734371) = box27686_5_gram515_run0 :=
  box27686_5_gram515_run0_eq

private def box27686_5_gram515_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram515_run0 0 0 1 7 (-39866347068119) false).map Grid.toRows)
private def box27686_5_gram515_left : Option (Grid 12) := box27686_5_gram515_leftRows.map Grid.ofRows
private theorem box27686_5_gram515_left_eq : splitChild? row27686Orientation.signs box27686_5_gram515_run0 0 0 1 7 (-39866347068119) false = box27686_5_gram515_left := by decide +kernel

private def box27686_5_gram515_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram515_run0 0 0 1 7 (-39866347068119) true).map Grid.toRows)
private def box27686_5_gram515_right : Option (Grid 12) := box27686_5_gram515_rightRows.map Grid.ofRows
private theorem box27686_5_gram515_right_eq : splitChild? row27686Orientation.signs box27686_5_gram515_run0 0 0 1 7 (-39866347068119) true = box27686_5_gram515_right := by decide +kernel

private def box27686_5_gram516_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram515_left.bind (run row27686Orientation.signs 8 0x817481738490984084a78073a4717031))).map Grid.toRows)
private def box27686_5_gram516_run0 : Option (Grid 12) := box27686_5_gram516_run0Rows.map Grid.ofRows
private theorem box27686_5_gram516_run0_eq : (box27686_5_gram515_left.bind (run row27686Orientation.signs 8 0x817481738490984084a78073a4717031)) = box27686_5_gram516_run0 := by decide +kernel

private theorem box27686_5_gram516_run : box27686_5_gram515_left.bind (run row27686Orientation.signs 8 0x817481738490984084a78073a4717031) = box27686_5_gram516_run0 :=
  box27686_5_gram516_run0_eq

def box27686_5_gram516 : Tree 12 := .close 8 0x817481738490984084a78073a4717031
private theorem box27686_5_gram516_checked : box27686_5_gram516.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram515_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram516_run (by decide +kernel)

private def box27686_5_gram517_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram515_right.bind (run row27686Orientation.signs 6 0x923032707081807370818073))).map Grid.toRows)
private def box27686_5_gram517_run0 : Option (Grid 12) := box27686_5_gram517_run0Rows.map Grid.ofRows
private theorem box27686_5_gram517_run0_eq : (box27686_5_gram515_right.bind (run row27686Orientation.signs 6 0x923032707081807370818073)) = box27686_5_gram517_run0 := by decide +kernel

private theorem box27686_5_gram517_run : box27686_5_gram515_right.bind (run row27686Orientation.signs 6 0x923032707081807370818073) = box27686_5_gram517_run0 :=
  box27686_5_gram517_run0_eq

private def box27686_5_gram517_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram517_run0 0 0 1 10 (39866347068118) false).map Grid.toRows)
private def box27686_5_gram517_left : Option (Grid 12) := box27686_5_gram517_leftRows.map Grid.ofRows
private theorem box27686_5_gram517_left_eq : splitChild? row27686Orientation.signs box27686_5_gram517_run0 0 0 1 10 (39866347068118) false = box27686_5_gram517_left := by decide +kernel

private def box27686_5_gram517_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram517_run0 0 0 1 10 (39866347068118) true).map Grid.toRows)
private def box27686_5_gram517_right : Option (Grid 12) := box27686_5_gram517_rightRows.map Grid.ofRows
private theorem box27686_5_gram517_right_eq : splitChild? row27686Orientation.signs box27686_5_gram517_run0 0 0 1 10 (39866347068118) true = box27686_5_gram517_right := by decide +kernel

private def box27686_5_gram518_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram517_left.bind (run row27686Orientation.signs 19 0x765343906372708140818490327084a78173807387a17081765198308173807387a175a1a471))).map Grid.toRows)
private def box27686_5_gram518_run0 : Option (Grid 12) := box27686_5_gram518_run0Rows.map Grid.ofRows
private theorem box27686_5_gram518_run0_eq : (box27686_5_gram517_left.bind (run row27686Orientation.signs 19 0x765343906372708140818490327084a78173807387a17081765198308173807387a175a1a471)) = box27686_5_gram518_run0 := by decide +kernel

private theorem box27686_5_gram518_run : box27686_5_gram517_left.bind (run row27686Orientation.signs 19 0x765343906372708140818490327084a78173807387a17081765198308173807387a175a1a471) = box27686_5_gram518_run0 :=
  box27686_5_gram518_run0_eq

private def box27686_5_gram518_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram518_run0 0 0 3 7 (96085928685271) false).map Grid.toRows)
private def box27686_5_gram518_left : Option (Grid 12) := box27686_5_gram518_leftRows.map Grid.ofRows
private theorem box27686_5_gram518_left_eq : splitChild? row27686Orientation.signs box27686_5_gram518_run0 0 0 3 7 (96085928685271) false = box27686_5_gram518_left := by decide +kernel

private def box27686_5_gram518_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram518_run0 0 0 3 7 (96085928685271) true).map Grid.toRows)
private def box27686_5_gram518_right : Option (Grid 12) := box27686_5_gram518_rightRows.map Grid.ofRows
private theorem box27686_5_gram518_right_eq : splitChild? row27686Orientation.signs box27686_5_gram518_run0 0 0 3 7 (96085928685271) true = box27686_5_gram518_right := by decide +kernel

private def box27686_5_gram519_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram518_left.bind (run row27686Orientation.signs 11 0x7653637232707081b783817380737653637270313270))).map Grid.toRows)
private def box27686_5_gram519_run0 : Option (Grid 12) := box27686_5_gram519_run0Rows.map Grid.ofRows
private theorem box27686_5_gram519_run0_eq : (box27686_5_gram518_left.bind (run row27686Orientation.signs 11 0x7653637232707081b783817380737653637270313270)) = box27686_5_gram519_run0 := by decide +kernel

private theorem box27686_5_gram519_run : box27686_5_gram518_left.bind (run row27686Orientation.signs 11 0x7653637232707081b783817380737653637270313270) = box27686_5_gram519_run0 :=
  box27686_5_gram519_run0_eq

private def box27686_5_gram519_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram519_run0 0 0 1 7 (-28078501083034) false).map Grid.toRows)
private def box27686_5_gram519_left : Option (Grid 12) := box27686_5_gram519_leftRows.map Grid.ofRows
private theorem box27686_5_gram519_left_eq : splitChild? row27686Orientation.signs box27686_5_gram519_run0 0 0 1 7 (-28078501083034) false = box27686_5_gram519_left := by decide +kernel

private def box27686_5_gram519_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram519_run0 0 0 1 7 (-28078501083034) true).map Grid.toRows)
private def box27686_5_gram519_right : Option (Grid 12) := box27686_5_gram519_rightRows.map Grid.ofRows
private theorem box27686_5_gram519_right_eq : splitChild? row27686Orientation.signs box27686_5_gram519_run0 0 0 1 7 (-28078501083034) true = box27686_5_gram519_right := by decide +kernel

private def box27686_5_gram520_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram519_left.bind (run row27686Orientation.signs 5 0x8174817384a1a4718490))).map Grid.toRows)
private def box27686_5_gram520_run0 : Option (Grid 12) := box27686_5_gram520_run0Rows.map Grid.ofRows
private theorem box27686_5_gram520_run0_eq : (box27686_5_gram519_left.bind (run row27686Orientation.signs 5 0x8174817384a1a4718490)) = box27686_5_gram520_run0 := by decide +kernel

private theorem box27686_5_gram520_run : box27686_5_gram519_left.bind (run row27686Orientation.signs 5 0x8174817384a1a4718490) = box27686_5_gram520_run0 :=
  box27686_5_gram520_run0_eq

def box27686_5_gram520 : Tree 12 := .close 5 0x8174817384a1a4718490
private theorem box27686_5_gram520_checked : box27686_5_gram520.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram519_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram520_run (by decide +kernel)

private def box27686_5_gram521_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram519_right.bind (run row27686Orientation.signs 32 0x82b68273b2538640b3a8ba87b586528664a58073a65363726072763287a184a1b78140815371854175418640634063b996b864a5b193b183918385738273527381738073a65376536372607287a184a140815471537184909180327098408640b3a864a581738073a6537653607287a175a184a1a4715471a371537143714071754170318490))).map Grid.toRows)
private def box27686_5_gram521_run0 : Option (Grid 12) := box27686_5_gram521_run0Rows.map Grid.ofRows
private theorem box27686_5_gram521_run0_eq : (box27686_5_gram519_right.bind (run row27686Orientation.signs 32 0x82b68273b2538640b3a8ba87b586528664a58073a65363726072763287a184a1b78140815371854175418640634063b996b864a5b193b183918385738273527381738073a65376536372607287a184a140815471537184909180327098408640b3a864a581738073a6537653607287a175a184a1a4715471a371537143714071754170318490)) = box27686_5_gram521_run0 := by decide +kernel

private def box27686_5_gram521_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram521_run0.bind (run row27686Orientation.signs 32 0x82b68273b2538640b3a8ba87b586528664a58073a65363726072763287a184a1b78140815371854175418640634063b996b864a5b193b183918385738273527381738073a653))).map Grid.toRows)
private def box27686_5_gram521_run32 : Option (Grid 12) := box27686_5_gram521_run32Rows.map Grid.ofRows
private theorem box27686_5_gram521_run32_eq : (box27686_5_gram521_run0.bind (run row27686Orientation.signs 32 0x82b68273b2538640b3a8ba87b586528664a58073a65363726072763287a184a1b78140815371854175418640634063b996b864a5b193b183918385738273527381738073a653)) = box27686_5_gram521_run32 := by decide +kernel

private def box27686_5_gram521_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram521_run32.bind (run row27686Orientation.signs 3 0x82b68273b253))).map Grid.toRows)
private def box27686_5_gram521_run64 : Option (Grid 12) := box27686_5_gram521_run64Rows.map Grid.ofRows
private theorem box27686_5_gram521_run64_eq : (box27686_5_gram521_run32.bind (run row27686Orientation.signs 3 0x82b68273b253)) = box27686_5_gram521_run64 := by decide +kernel

private theorem box27686_5_gram521_run : box27686_5_gram519_right.bind (run row27686Orientation.signs 67 0x82b68273b2538640b3a8ba87b586528664a58073a65363726072763287a184a1b78140815371854175418640634063b996b864a5b193b183918385738273527381738073a65376536372607287a184a140815471537184909180327098408640b3a864a581738073a6537653607287a175a184a1a4715471a371537143714071754170318490) = box27686_5_gram521_run64 :=
  run_from_eq row27686Orientation.signs 32 35 0x82b68273b2538640b3a8ba87b586528664a58073a65363726072763287a184a1b78140815371854175418640634063b996b864a5b193b183918385738273527381738073a65376536372607287a184a140815471537184909180327098408640b3a864a581738073a6537653607287a175a184a1a4715471a371537143714071754170318490 box27686_5_gram521_run0_eq (run_from_eq row27686Orientation.signs 32 3 0x82b68273b2538640b3a8ba87b586528664a58073a65363726072763287a184a1b78140815371854175418640634063b996b864a5b193b183918385738273527381738073a653 box27686_5_gram521_run32_eq (box27686_5_gram521_run64_eq))

def box27686_5_gram521 : Tree 12 := .close 67 0x82b68273b2538640b3a8ba87b586528664a58073a65363726072763287a184a1b78140815371854175418640634063b996b864a5b193b183918385738273527381738073a65376536372607287a184a140815471537184909180327098408640b3a864a581738073a6537653607287a175a184a1a4715471a371537143714071754170318490
private theorem box27686_5_gram521_checked : box27686_5_gram521.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram519_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram521_run (by decide +kernel)

def box27686_5_gram519 : Tree 12 := .split 11 0x7653637232707081b783817380737653637270313270 1 7 (-28078501083034) box27686_5_gram520 box27686_5_gram521
private theorem box27686_5_gram519_checked : box27686_5_gram519.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram518_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram519_run box27686_5_gram519_left_eq box27686_5_gram519_right_eq box27686_5_gram520_checked box27686_5_gram521_checked

private def box27686_5_gram522_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram518_right.bind (run row27686Orientation.signs 32 0xb08660846453b062b2a1ba81ba71a27184906490b190b7808640634086b996b8b09863874387608764a5b1832173a653b06276326451637032709650864063b996b8b398b2976187608764a5a653504363726072763284a154a150a1b781a481a08170814081954198319031803192a0849043903270864063b996b8b398438764a5a974b19397839183b0838173a65376536372607287a184a154a1a481a08170814081a271983190318031849032709840864064a5b183918381732173807376536372607287a184a154a1a4817081408180318490918032709840b3a8a983b78384738173a073807376536372a37170313270))).map Grid.toRows)
private def box27686_5_gram522_run0 : Option (Grid 12) := box27686_5_gram522_run0Rows.map Grid.ofRows
private theorem box27686_5_gram522_run0_eq : (box27686_5_gram518_right.bind (run row27686Orientation.signs 32 0xb08660846453b062b2a1ba81ba71a27184906490b190b7808640634086b996b8b09863874387608764a5b1832173a653b06276326451637032709650864063b996b8b398b2976187608764a5a653504363726072763284a154a150a1b781a481a08170814081954198319031803192a0849043903270864063b996b8b398438764a5a974b19397839183b0838173a65376536372607287a184a154a1a481a08170814081a271983190318031849032709840864064a5b183918381732173807376536372607287a184a154a1a4817081408180318490918032709840b3a8a983b78384738173a073807376536372a37170313270)) = box27686_5_gram522_run0 := by decide +kernel

private def box27686_5_gram522_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram522_run0.bind (run row27686Orientation.signs 32 0xb08660846453b062b2a1ba81ba71a27184906490b190b7808640634086b996b8b09863874387608764a5b1832173a653b06276326451637032709650864063b996b8b398b2976187608764a5a653504363726072763284a154a150a1b781a481a08170814081954198319031803192a0849043903270864063b996b8b398438764a5a974b19397839183b0838173a65376536372607287a184a154a1a481a08170814081a2719831903180318490327098408640))).map Grid.toRows)
private def box27686_5_gram522_run32 : Option (Grid 12) := box27686_5_gram522_run32Rows.map Grid.ofRows
private theorem box27686_5_gram522_run32_eq : (box27686_5_gram522_run0.bind (run row27686Orientation.signs 32 0xb08660846453b062b2a1ba81ba71a27184906490b190b7808640634086b996b8b09863874387608764a5b1832173a653b06276326451637032709650864063b996b8b398b2976187608764a5a653504363726072763284a154a150a1b781a481a08170814081954198319031803192a0849043903270864063b996b8b398438764a5a974b19397839183b0838173a65376536372607287a184a154a1a481a08170814081a2719831903180318490327098408640)) = box27686_5_gram522_run32 := by decide +kernel

private def box27686_5_gram522_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram522_run32.bind (run row27686Orientation.signs 32 0xb08660846453b062b2a1ba81ba71a27184906490b190b7808640634086b996b8b09863874387608764a5b1832173a653b06276326451637032709650864063b996b8b398b2976187608764a5a653504363726072763284a154a150a1b781a481a08170814081954198319031803192a084904390))).map Grid.toRows)
private def box27686_5_gram522_run64 : Option (Grid 12) := box27686_5_gram522_run64Rows.map Grid.ofRows
private theorem box27686_5_gram522_run64_eq : (box27686_5_gram522_run32.bind (run row27686Orientation.signs 32 0xb08660846453b062b2a1ba81ba71a27184906490b190b7808640634086b996b8b09863874387608764a5b1832173a653b06276326451637032709650864063b996b8b398b2976187608764a5a653504363726072763284a154a150a1b781a481a08170814081954198319031803192a084904390)) = box27686_5_gram522_run64 := by decide +kernel

private def box27686_5_gram522_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram522_run64.bind (run row27686Orientation.signs 26 0xb08660846453b062b2a1ba81ba71a27184906490b190b7808640634086b996b8b09863874387608764a5b1832173a653b0627632))).map Grid.toRows)
private def box27686_5_gram522_run96 : Option (Grid 12) := box27686_5_gram522_run96Rows.map Grid.ofRows
private theorem box27686_5_gram522_run96_eq : (box27686_5_gram522_run64.bind (run row27686Orientation.signs 26 0xb08660846453b062b2a1ba81ba71a27184906490b190b7808640634086b996b8b09863874387608764a5b1832173a653b0627632)) = box27686_5_gram522_run96 := by decide +kernel

private theorem box27686_5_gram522_run : box27686_5_gram518_right.bind (run row27686Orientation.signs 122 0xb08660846453b062b2a1ba81ba71a27184906490b190b7808640634086b996b8b09863874387608764a5b1832173a653b06276326451637032709650864063b996b8b398b2976187608764a5a653504363726072763284a154a150a1b781a481a08170814081954198319031803192a0849043903270864063b996b8b398438764a5a974b19397839183b0838173a65376536372607287a184a154a1a481a08170814081a271983190318031849032709840864064a5b183918381732173807376536372607287a184a154a1a4817081408180318490918032709840b3a8a983b78384738173a073807376536372a37170313270) = box27686_5_gram522_run96 :=
  run_from_eq row27686Orientation.signs 32 90 0xb08660846453b062b2a1ba81ba71a27184906490b190b7808640634086b996b8b09863874387608764a5b1832173a653b06276326451637032709650864063b996b8b398b2976187608764a5a653504363726072763284a154a150a1b781a481a08170814081954198319031803192a0849043903270864063b996b8b398438764a5a974b19397839183b0838173a65376536372607287a184a154a1a481a08170814081a271983190318031849032709840864064a5b183918381732173807376536372607287a184a154a1a4817081408180318490918032709840b3a8a983b78384738173a073807376536372a37170313270 box27686_5_gram522_run0_eq (run_from_eq row27686Orientation.signs 32 58 0xb08660846453b062b2a1ba81ba71a27184906490b190b7808640634086b996b8b09863874387608764a5b1832173a653b06276326451637032709650864063b996b8b398b2976187608764a5a653504363726072763284a154a150a1b781a481a08170814081954198319031803192a0849043903270864063b996b8b398438764a5a974b19397839183b0838173a65376536372607287a184a154a1a481a08170814081a2719831903180318490327098408640 box27686_5_gram522_run32_eq (run_from_eq row27686Orientation.signs 32 26 0xb08660846453b062b2a1ba81ba71a27184906490b190b7808640634086b996b8b09863874387608764a5b1832173a653b06276326451637032709650864063b996b8b398b2976187608764a5a653504363726072763284a154a150a1b781a481a08170814081954198319031803192a084904390 box27686_5_gram522_run64_eq (box27686_5_gram522_run96_eq)))

def box27686_5_gram522 : Tree 12 := .close 122 0xb08660846453b062b2a1ba81ba71a27184906490b190b7808640634086b996b8b09863874387608764a5b1832173a653b06276326451637032709650864063b996b8b398b2976187608764a5a653504363726072763284a154a150a1b781a481a08170814081954198319031803192a0849043903270864063b996b8b398438764a5a974b19397839183b0838173a65376536372607287a184a154a1a481a08170814081a271983190318031849032709840864064a5b183918381732173807376536372607287a184a154a1a4817081408180318490918032709840b3a8a983b78384738173a073807376536372a37170313270
private theorem box27686_5_gram522_checked : box27686_5_gram522.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram518_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram522_run (by decide +kernel)

def box27686_5_gram518 : Tree 12 := .split 19 0x765343906372708140818490327084a78173807387a17081765198308173807387a175a1a471 3 7 (96085928685271) box27686_5_gram519 box27686_5_gram522
private theorem box27686_5_gram518_checked : box27686_5_gram518.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram517_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram518_run box27686_5_gram518_left_eq box27686_5_gram518_right_eq box27686_5_gram519_checked box27686_5_gram522_checked

private def box27686_5_gram523_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram517_right.bind (run row27686Orientation.signs 1 0x87a1))).map Grid.toRows)
private def box27686_5_gram523_run0 : Option (Grid 12) := box27686_5_gram523_run0Rows.map Grid.ofRows
private theorem box27686_5_gram523_run0_eq : (box27686_5_gram517_right.bind (run row27686Orientation.signs 1 0x87a1)) = box27686_5_gram523_run0 := by decide +kernel

private theorem box27686_5_gram523_run : box27686_5_gram517_right.bind (run row27686Orientation.signs 1 0x87a1) = box27686_5_gram523_run0 :=
  box27686_5_gram523_run0_eq

private def box27686_5_gram523_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram523_run0 0 0 3 7 (96085928685271) false).map Grid.toRows)
private def box27686_5_gram523_left : Option (Grid 12) := box27686_5_gram523_leftRows.map Grid.ofRows
private theorem box27686_5_gram523_left_eq : splitChild? row27686Orientation.signs box27686_5_gram523_run0 0 0 3 7 (96085928685271) false = box27686_5_gram523_left := by decide +kernel

private def box27686_5_gram523_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram523_run0 0 0 3 7 (96085928685271) true).map Grid.toRows)
private def box27686_5_gram523_right : Option (Grid 12) := box27686_5_gram523_rightRows.map Grid.ofRows
private theorem box27686_5_gram523_right_eq : splitChild? row27686Orientation.signs box27686_5_gram523_run0 0 0 3 7 (96085928685271) true = box27686_5_gram523_right := by decide +kernel

private def box27686_5_gram524_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram523_left.bind (run row27686Orientation.signs 1 0x8173))).map Grid.toRows)
private def box27686_5_gram524_run0 : Option (Grid 12) := box27686_5_gram524_run0Rows.map Grid.ofRows
private theorem box27686_5_gram524_run0_eq : (box27686_5_gram523_left.bind (run row27686Orientation.signs 1 0x8173)) = box27686_5_gram524_run0 := by decide +kernel

private theorem box27686_5_gram524_run : box27686_5_gram523_left.bind (run row27686Orientation.signs 1 0x8173) = box27686_5_gram524_run0 :=
  box27686_5_gram524_run0_eq

private def box27686_5_gram524_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram524_run0 0 0 1 7 (-28078501083034) false).map Grid.toRows)
private def box27686_5_gram524_left : Option (Grid 12) := box27686_5_gram524_leftRows.map Grid.ofRows
private theorem box27686_5_gram524_left_eq : splitChild? row27686Orientation.signs box27686_5_gram524_run0 0 0 1 7 (-28078501083034) false = box27686_5_gram524_left := by decide +kernel

private def box27686_5_gram524_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram524_run0 0 0 1 7 (-28078501083034) true).map Grid.toRows)
private def box27686_5_gram524_right : Option (Grid 12) := box27686_5_gram524_rightRows.map Grid.ofRows
private theorem box27686_5_gram524_right_eq : splitChild? row27686Orientation.signs box27686_5_gram524_run0 0 0 1 7 (-28078501083034) true = box27686_5_gram524_right := by decide +kernel

private def box27686_5_gram525_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram524_left.bind (run row27686Orientation.signs 20 0x987197417194917481748493978391838173984387a184a1437184909180984084a743a7a471a371))).map Grid.toRows)
private def box27686_5_gram525_run0 : Option (Grid 12) := box27686_5_gram525_run0Rows.map Grid.ofRows
private theorem box27686_5_gram525_run0_eq : (box27686_5_gram524_left.bind (run row27686Orientation.signs 20 0x987197417194917481748493978391838173984387a184a1437184909180984084a743a7a471a371)) = box27686_5_gram525_run0 := by decide +kernel

private theorem box27686_5_gram525_run : box27686_5_gram524_left.bind (run row27686Orientation.signs 20 0x987197417194917481748493978391838173984387a184a1437184909180984084a743a7a471a371) = box27686_5_gram525_run0 :=
  box27686_5_gram525_run0_eq

def box27686_5_gram525 : Tree 12 := .close 20 0x987197417194917481748493978391838173984387a184a1437184909180984084a743a7a471a371
private theorem box27686_5_gram525_checked : box27686_5_gram525.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram524_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram525_run (by decide +kernel)

private def box27686_5_gram526_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram524_right.bind (run row27686Orientation.signs 18 0x6072765386206320847382736072857153718490327098308073765375a1437170316320))).map Grid.toRows)
private def box27686_5_gram526_run0 : Option (Grid 12) := box27686_5_gram526_run0Rows.map Grid.ofRows
private theorem box27686_5_gram526_run0_eq : (box27686_5_gram524_right.bind (run row27686Orientation.signs 18 0x6072765386206320847382736072857153718490327098308073765375a1437170316320)) = box27686_5_gram526_run0 := by decide +kernel

private theorem box27686_5_gram526_run : box27686_5_gram524_right.bind (run row27686Orientation.signs 18 0x6072765386206320847382736072857153718490327098308073765375a1437170316320) = box27686_5_gram526_run0 :=
  box27686_5_gram526_run0_eq

private def box27686_5_gram526_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram526_run0 0 0 1 10 (51654193053203) false).map Grid.toRows)
private def box27686_5_gram526_left : Option (Grid 12) := box27686_5_gram526_leftRows.map Grid.ofRows
private theorem box27686_5_gram526_left_eq : splitChild? row27686Orientation.signs box27686_5_gram526_run0 0 0 1 10 (51654193053203) false = box27686_5_gram526_left := by decide +kernel

private def box27686_5_gram526_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram526_run0 0 0 1 10 (51654193053203) true).map Grid.toRows)
private def box27686_5_gram526_right : Option (Grid 12) := box27686_5_gram526_rightRows.map Grid.ofRows
private theorem box27686_5_gram526_right_eq : splitChild? row27686Orientation.signs box27686_5_gram526_run0 0 0 1 10 (51654193053203) true = box27686_5_gram526_right := by decide +kernel

private def box27686_5_gram527_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram526_left.bind (run row27686Orientation.signs 32 0x82b6b2868265867352637653b2536352763285a16370b39863876087b58652868265607276329840864063a864a5a6858573827352738073a6536372607287a184a14081537164518490864064a561a5a68581738073a653765387a185a175a184a154a1a471a3716320))).map Grid.toRows)
private def box27686_5_gram527_run0 : Option (Grid 12) := box27686_5_gram527_run0Rows.map Grid.ofRows
private theorem box27686_5_gram527_run0_eq : (box27686_5_gram526_left.bind (run row27686Orientation.signs 32 0x82b6b2868265867352637653b2536352763285a16370b39863876087b58652868265607276329840864063a864a5a6858573827352738073a6536372607287a184a14081537164518490864064a561a5a68581738073a653765387a185a175a184a154a1a471a3716320)) = box27686_5_gram527_run0 := by decide +kernel

private def box27686_5_gram527_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram527_run0.bind (run row27686Orientation.signs 21 0x82b6b2868265867352637653b2536352763285a16370b39863876087b586528682656072763298408640))).map Grid.toRows)
private def box27686_5_gram527_run32 : Option (Grid 12) := box27686_5_gram527_run32Rows.map Grid.ofRows
private theorem box27686_5_gram527_run32_eq : (box27686_5_gram527_run0.bind (run row27686Orientation.signs 21 0x82b6b2868265867352637653b2536352763285a16370b39863876087b586528682656072763298408640)) = box27686_5_gram527_run32 := by decide +kernel

private theorem box27686_5_gram527_run : box27686_5_gram526_left.bind (run row27686Orientation.signs 53 0x82b6b2868265867352637653b2536352763285a16370b39863876087b58652868265607276329840864063a864a5a6858573827352738073a6536372607287a184a14081537164518490864064a561a5a68581738073a653765387a185a175a184a154a1a471a3716320) = box27686_5_gram527_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x82b6b2868265867352637653b2536352763285a16370b39863876087b58652868265607276329840864063a864a5a6858573827352738073a6536372607287a184a14081537164518490864064a561a5a68581738073a653765387a185a175a184a154a1a471a3716320 box27686_5_gram527_run0_eq (box27686_5_gram527_run32_eq)

def box27686_5_gram527 : Tree 12 := .close 53 0x82b6b2868265867352637653b2536352763285a16370b39863876087b58652868265607276329840864063a864a5a6858573827352738073a6536372607287a184a14081537164518490864064a561a5a68581738073a653765387a185a175a184a154a1a471a3716320
private theorem box27686_5_gram527_checked : box27686_5_gram527.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram526_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram527_run (by decide +kernel)

private def box27686_5_gram528_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram526_right.bind (run row27686Orientation.signs 32 0x64516490964096b86187608786756475617564536072763287a1984063a864a5a68585738173a653635287a185a184a14081864052738173607287a184a1408154715371645164a561a5a685857381738073a653765387a185a175a184a154a1a471a3716320))).map Grid.toRows)
private def box27686_5_gram528_run0 : Option (Grid 12) := box27686_5_gram528_run0Rows.map Grid.ofRows
private theorem box27686_5_gram528_run0_eq : (box27686_5_gram526_right.bind (run row27686Orientation.signs 32 0x64516490964096b86187608786756475617564536072763287a1984063a864a5a68585738173a653635287a185a184a14081864052738173607287a184a1408154715371645164a561a5a685857381738073a653765387a185a175a184a154a1a471a3716320)) = box27686_5_gram528_run0 := by decide +kernel

private def box27686_5_gram528_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram528_run0.bind (run row27686Orientation.signs 19 0x64516490964096b86187608786756475617564536072763287a1984063a864a5a68585738173))).map Grid.toRows)
private def box27686_5_gram528_run32 : Option (Grid 12) := box27686_5_gram528_run32Rows.map Grid.ofRows
private theorem box27686_5_gram528_run32_eq : (box27686_5_gram528_run0.bind (run row27686Orientation.signs 19 0x64516490964096b86187608786756475617564536072763287a1984063a864a5a68585738173)) = box27686_5_gram528_run32 := by decide +kernel

private theorem box27686_5_gram528_run : box27686_5_gram526_right.bind (run row27686Orientation.signs 51 0x64516490964096b86187608786756475617564536072763287a1984063a864a5a68585738173a653635287a185a184a14081864052738173607287a184a1408154715371645164a561a5a685857381738073a653765387a185a175a184a154a1a471a3716320) = box27686_5_gram528_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x64516490964096b86187608786756475617564536072763287a1984063a864a5a68585738173a653635287a185a184a14081864052738173607287a184a1408154715371645164a561a5a685857381738073a653765387a185a175a184a154a1a471a3716320 box27686_5_gram528_run0_eq (box27686_5_gram528_run32_eq)

def box27686_5_gram528 : Tree 12 := .close 51 0x64516490964096b86187608786756475617564536072763287a1984063a864a5a68585738173a653635287a185a184a14081864052738173607287a184a1408154715371645164a561a5a685857381738073a653765387a185a175a184a154a1a471a3716320
private theorem box27686_5_gram528_checked : box27686_5_gram528.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram526_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram528_run (by decide +kernel)

def box27686_5_gram526 : Tree 12 := .split 18 0x6072765386206320847382736072857153718490327098308073765375a1437170316320 1 10 (51654193053203) box27686_5_gram527 box27686_5_gram528
private theorem box27686_5_gram526_checked : box27686_5_gram526.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram524_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram526_run box27686_5_gram526_left_eq box27686_5_gram526_right_eq box27686_5_gram527_checked box27686_5_gram528_checked

def box27686_5_gram524 : Tree 12 := .split 1 0x8173 1 7 (-28078501083034) box27686_5_gram525 box27686_5_gram526
private theorem box27686_5_gram524_checked : box27686_5_gram524.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram523_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram524_run box27686_5_gram524_left_eq box27686_5_gram524_right_eq box27686_5_gram525_checked box27686_5_gram526_checked

private def box27686_5_gram529_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram523_right.bind (run row27686Orientation.signs 11 0x983191838473b783817387a191809830817380737031))).map Grid.toRows)
private def box27686_5_gram529_run0 : Option (Grid 12) := box27686_5_gram529_run0Rows.map Grid.ofRows
private theorem box27686_5_gram529_run0_eq : (box27686_5_gram523_right.bind (run row27686Orientation.signs 11 0x983191838473b783817387a191809830817380737031)) = box27686_5_gram529_run0 := by decide +kernel

private theorem box27686_5_gram529_run : box27686_5_gram523_right.bind (run row27686Orientation.signs 11 0x983191838473b783817387a191809830817380737031) = box27686_5_gram529_run0 :=
  box27686_5_gram529_run0_eq

private def box27686_5_gram529_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram529_run0 0 0 1 7 (-28078501083034) false).map Grid.toRows)
private def box27686_5_gram529_left : Option (Grid 12) := box27686_5_gram529_leftRows.map Grid.ofRows
private theorem box27686_5_gram529_left_eq : splitChild? row27686Orientation.signs box27686_5_gram529_run0 0 0 1 7 (-28078501083034) false = box27686_5_gram529_left := by decide +kernel

private def box27686_5_gram529_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram529_run0 0 0 1 7 (-28078501083034) true).map Grid.toRows)
private def box27686_5_gram529_right : Option (Grid 12) := box27686_5_gram529_rightRows.map Grid.ofRows
private theorem box27686_5_gram529_right_eq : splitChild? row27686Orientation.signs box27686_5_gram529_run0 0 0 1 7 (-28078501083034) true = box27686_5_gram529_right := by decide +kernel

private def box27686_5_gram530_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram529_left.bind (run row27686Orientation.signs 13 0x987197419174817497839183817387a184a19871a47197418490))).map Grid.toRows)
private def box27686_5_gram530_run0 : Option (Grid 12) := box27686_5_gram530_run0Rows.map Grid.ofRows
private theorem box27686_5_gram530_run0_eq : (box27686_5_gram529_left.bind (run row27686Orientation.signs 13 0x987197419174817497839183817387a184a19871a47197418490)) = box27686_5_gram530_run0 := by decide +kernel

private theorem box27686_5_gram530_run : box27686_5_gram529_left.bind (run row27686Orientation.signs 13 0x987197419174817497839183817387a184a19871a47197418490) = box27686_5_gram530_run0 :=
  box27686_5_gram530_run0_eq

def box27686_5_gram530 : Tree 12 := .close 13 0x987197419174817497839183817387a184a19871a47197418490
private theorem box27686_5_gram530_checked : box27686_5_gram530.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram529_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram530_run (by decide +kernel)

private def box27686_5_gram531_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram529_right.bind (run row27686Orientation.signs 25 0x6072765363206072765384906320b0832173607240818571537184903270b3a8a073807387a175a184a1a471a37143717031))).map Grid.toRows)
private def box27686_5_gram531_run0 : Option (Grid 12) := box27686_5_gram531_run0Rows.map Grid.ofRows
private theorem box27686_5_gram531_run0_eq : (box27686_5_gram529_right.bind (run row27686Orientation.signs 25 0x6072765363206072765384906320b0832173607240818571537184903270b3a8a073807387a175a184a1a471a37143717031)) = box27686_5_gram531_run0 := by decide +kernel

private theorem box27686_5_gram531_run : box27686_5_gram529_right.bind (run row27686Orientation.signs 25 0x6072765363206072765384906320b0832173607240818571537184903270b3a8a073807387a175a184a1a471a37143717031) = box27686_5_gram531_run0 :=
  box27686_5_gram531_run0_eq

private def box27686_5_gram531_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram531_run0 0 0 1 10 (51654193053203) false).map Grid.toRows)
private def box27686_5_gram531_left : Option (Grid 12) := box27686_5_gram531_leftRows.map Grid.ofRows
private theorem box27686_5_gram531_left_eq : splitChild? row27686Orientation.signs box27686_5_gram531_run0 0 0 1 10 (51654193053203) false = box27686_5_gram531_left := by decide +kernel

private def box27686_5_gram531_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram531_run0 0 0 1 10 (51654193053203) true).map Grid.toRows)
private def box27686_5_gram531_right : Option (Grid 12) := box27686_5_gram531_rightRows.map Grid.ofRows
private theorem box27686_5_gram531_right_eq : splitChild? row27686Orientation.signs box27686_5_gram531_run0 0 0 1 10 (51654193053203) true = box27686_5_gram531_right := by decide +kernel

private def box27686_5_gram532_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram531_left.bind (run row27686Orientation.signs 32 0x765176806180762086b996b860b8b098618761a580736072b062763287a17081a6906370327096509840864063b960a996b8b398b29764a5a685a97497838573817380735073a65376536372607287a185a184a150a1b781a0817081408154715371645195419731903192a08490b18098408640b09864a561a5a685a974b193a9839783918385738173a0738073a6537653b06287a185a175a184a154a1a081a471a371a2716320))).map Grid.toRows)
private def box27686_5_gram532_run0 : Option (Grid 12) := box27686_5_gram532_run0Rows.map Grid.ofRows
private theorem box27686_5_gram532_run0_eq : (box27686_5_gram531_left.bind (run row27686Orientation.signs 32 0x765176806180762086b996b860b8b098618761a580736072b062763287a17081a6906370327096509840864063b960a996b8b398b29764a5a685a97497838573817380735073a65376536372607287a185a184a150a1b781a0817081408154715371645195419731903192a08490b18098408640b09864a561a5a685a974b193a9839783918385738173a0738073a6537653b06287a185a175a184a154a1a081a471a371a2716320)) = box27686_5_gram532_run0 := by decide +kernel

private def box27686_5_gram532_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram532_run0.bind (run row27686Orientation.signs 32 0x765176806180762086b996b860b8b098618761a580736072b062763287a17081a6906370327096509840864063b960a996b8b398b29764a5a685a97497838573817380735073a65376536372607287a185a184a150a1b781a0817081408154715371645195419731))).map Grid.toRows)
private def box27686_5_gram532_run32 : Option (Grid 12) := box27686_5_gram532_run32Rows.map Grid.ofRows
private theorem box27686_5_gram532_run32_eq : (box27686_5_gram532_run0.bind (run row27686Orientation.signs 32 0x765176806180762086b996b860b8b098618761a580736072b062763287a17081a6906370327096509840864063b960a996b8b398b29764a5a685a97497838573817380735073a65376536372607287a185a184a150a1b781a0817081408154715371645195419731)) = box27686_5_gram532_run32 := by decide +kernel

private def box27686_5_gram532_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram532_run32.bind (run row27686Orientation.signs 20 0x765176806180762086b996b860b8b098618761a580736072b062763287a17081a690637032709650))).map Grid.toRows)
private def box27686_5_gram532_run64 : Option (Grid 12) := box27686_5_gram532_run64Rows.map Grid.ofRows
private theorem box27686_5_gram532_run64_eq : (box27686_5_gram532_run32.bind (run row27686Orientation.signs 20 0x765176806180762086b996b860b8b098618761a580736072b062763287a17081a690637032709650)) = box27686_5_gram532_run64 := by decide +kernel

private theorem box27686_5_gram532_run : box27686_5_gram531_left.bind (run row27686Orientation.signs 84 0x765176806180762086b996b860b8b098618761a580736072b062763287a17081a6906370327096509840864063b960a996b8b398b29764a5a685a97497838573817380735073a65376536372607287a185a184a150a1b781a0817081408154715371645195419731903192a08490b18098408640b09864a561a5a685a974b193a9839783918385738173a0738073a6537653b06287a185a175a184a154a1a081a471a371a2716320) = box27686_5_gram532_run64 :=
  run_from_eq row27686Orientation.signs 32 52 0x765176806180762086b996b860b8b098618761a580736072b062763287a17081a6906370327096509840864063b960a996b8b398b29764a5a685a97497838573817380735073a65376536372607287a185a184a150a1b781a0817081408154715371645195419731903192a08490b18098408640b09864a561a5a685a974b193a9839783918385738173a0738073a6537653b06287a185a175a184a154a1a081a471a371a2716320 box27686_5_gram532_run0_eq (run_from_eq row27686Orientation.signs 32 20 0x765176806180762086b996b860b8b098618761a580736072b062763287a17081a6906370327096509840864063b960a996b8b398b29764a5a685a97497838573817380735073a65376536372607287a185a184a150a1b781a0817081408154715371645195419731 box27686_5_gram532_run32_eq (box27686_5_gram532_run64_eq))

def box27686_5_gram532 : Tree 12 := .close 84 0x765176806180762086b996b860b8b098618761a580736072b062763287a17081a6906370327096509840864063b960a996b8b398b29764a5a685a97497838573817380735073a65376536372607287a185a184a150a1b781a0817081408154715371645195419731903192a08490b18098408640b09864a561a5a685a974b193a9839783918385738173a0738073a6537653b06287a185a175a184a154a1a081a471a371a2716320
private theorem box27686_5_gram532_checked : box27686_5_gram532.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram531_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram532_run (by decide +kernel)

private def box27686_5_gram533_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram531_right.bind (run row27686Orientation.signs 32 0x409898b6967586759653637276329541634063a864a5a69060a996b8a97497836072984086407653607287a184a1a081408154715371645164a561a5a685a9839183857381738073a653765387a185a175a184a154a1a471a3716320))).map Grid.toRows)
private def box27686_5_gram533_run0 : Option (Grid 12) := box27686_5_gram533_run0Rows.map Grid.ofRows
private theorem box27686_5_gram533_run0_eq : (box27686_5_gram531_right.bind (run row27686Orientation.signs 32 0x409898b6967586759653637276329541634063a864a5a69060a996b8a97497836072984086407653607287a184a1a081408154715371645164a561a5a685a9839183857381738073a653765387a185a175a184a154a1a471a3716320)) = box27686_5_gram533_run0 := by decide +kernel

private def box27686_5_gram533_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram533_run0.bind (run row27686Orientation.signs 14 0x409898b6967586759653637276329541634063a864a5a69060a996b8))).map Grid.toRows)
private def box27686_5_gram533_run32 : Option (Grid 12) := box27686_5_gram533_run32Rows.map Grid.ofRows
private theorem box27686_5_gram533_run32_eq : (box27686_5_gram533_run0.bind (run row27686Orientation.signs 14 0x409898b6967586759653637276329541634063a864a5a69060a996b8)) = box27686_5_gram533_run32 := by decide +kernel

private theorem box27686_5_gram533_run : box27686_5_gram531_right.bind (run row27686Orientation.signs 46 0x409898b6967586759653637276329541634063a864a5a69060a996b8a97497836072984086407653607287a184a1a081408154715371645164a561a5a685a9839183857381738073a653765387a185a175a184a154a1a471a3716320) = box27686_5_gram533_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x409898b6967586759653637276329541634063a864a5a69060a996b8a97497836072984086407653607287a184a1a081408154715371645164a561a5a685a9839183857381738073a653765387a185a175a184a154a1a471a3716320 box27686_5_gram533_run0_eq (box27686_5_gram533_run32_eq)

def box27686_5_gram533 : Tree 12 := .close 46 0x409898b6967586759653637276329541634063a864a5a69060a996b8a97497836072984086407653607287a184a1a081408154715371645164a561a5a685a9839183857381738073a653765387a185a175a184a154a1a471a3716320
private theorem box27686_5_gram533_checked : box27686_5_gram533.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram531_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram533_run (by decide +kernel)

def box27686_5_gram531 : Tree 12 := .split 25 0x6072765363206072765384906320b0832173607240818571537184903270b3a8a073807387a175a184a1a471a37143717031 1 10 (51654193053203) box27686_5_gram532 box27686_5_gram533
private theorem box27686_5_gram531_checked : box27686_5_gram531.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram529_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram531_run box27686_5_gram531_left_eq box27686_5_gram531_right_eq box27686_5_gram532_checked box27686_5_gram533_checked

def box27686_5_gram529 : Tree 12 := .split 11 0x983191838473b783817387a191809830817380737031 1 7 (-28078501083034) box27686_5_gram530 box27686_5_gram531
private theorem box27686_5_gram529_checked : box27686_5_gram529.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram523_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram529_run box27686_5_gram529_left_eq box27686_5_gram529_right_eq box27686_5_gram530_checked box27686_5_gram531_checked

def box27686_5_gram523 : Tree 12 := .split 1 0x87a1 3 7 (96085928685271) box27686_5_gram524 box27686_5_gram529
private theorem box27686_5_gram523_checked : box27686_5_gram523.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram517_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram523_run box27686_5_gram523_left_eq box27686_5_gram523_right_eq box27686_5_gram524_checked box27686_5_gram529_checked

def box27686_5_gram517 : Tree 12 := .split 6 0x923032707081807370818073 1 10 (39866347068118) box27686_5_gram518 box27686_5_gram523
private theorem box27686_5_gram517_checked : box27686_5_gram517.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram515_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram517_run box27686_5_gram517_left_eq box27686_5_gram517_right_eq box27686_5_gram518_checked box27686_5_gram523_checked

def box27686_5_gram515 : Tree 12 := .split 4 0xa287849382734371 1 7 (-39866347068119) box27686_5_gram516 box27686_5_gram517
theorem box27686_5_gram515_checked : box27686_5_gram515.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram497_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram515_run box27686_5_gram515_left_eq box27686_5_gram515_right_eq box27686_5_gram516_checked box27686_5_gram517_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
