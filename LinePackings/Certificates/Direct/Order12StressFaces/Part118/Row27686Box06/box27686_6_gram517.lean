module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box06.Bounds

/-! # Gram checks for row 27686 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_6_gram517_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram499_right.bind (run row27686Orientation.signs 2 0x84934371))).map Grid.toRows)
private def box27686_6_gram517_run0 : Option (Grid 12) := box27686_6_gram517_run0Rows.map Grid.ofRows
private theorem box27686_6_gram517_run0_eq : (box27686_6_gram499_right.bind (run row27686Orientation.signs 2 0x84934371)) = box27686_6_gram517_run0 := by decide +kernel

private theorem box27686_6_gram517_run : box27686_6_gram499_right.bind (run row27686Orientation.signs 2 0x84934371) = box27686_6_gram517_run0 :=
  box27686_6_gram517_run0_eq

private def box27686_6_gram517_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram517_run0 0 0 1 7 (-40359845613659) false).map Grid.toRows)
private def box27686_6_gram517_left : Option (Grid 12) := box27686_6_gram517_leftRows.map Grid.ofRows
private theorem box27686_6_gram517_left_eq : splitChild? row27686Orientation.signs box27686_6_gram517_run0 0 0 1 7 (-40359845613659) false = box27686_6_gram517_left := by decide +kernel

private def box27686_6_gram517_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram517_run0 0 0 1 7 (-40359845613659) true).map Grid.toRows)
private def box27686_6_gram517_right : Option (Grid 12) := box27686_6_gram517_rightRows.map Grid.ofRows
private theorem box27686_6_gram517_right_eq : splitChild? row27686Orientation.signs box27686_6_gram517_run0 0 0 1 7 (-40359845613659) true = box27686_6_gram517_right := by decide +kernel

private def box27686_6_gram518_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram517_left.bind (run row27686Orientation.signs 8 0x817481738490984084a78073a4717031))).map Grid.toRows)
private def box27686_6_gram518_run0 : Option (Grid 12) := box27686_6_gram518_run0Rows.map Grid.ofRows
private theorem box27686_6_gram518_run0_eq : (box27686_6_gram517_left.bind (run row27686Orientation.signs 8 0x817481738490984084a78073a4717031)) = box27686_6_gram518_run0 := by decide +kernel

private theorem box27686_6_gram518_run : box27686_6_gram517_left.bind (run row27686Orientation.signs 8 0x817481738490984084a78073a4717031) = box27686_6_gram518_run0 :=
  box27686_6_gram518_run0_eq

def box27686_6_gram518 : Tree 12 := .close 8 0x817481738490984084a78073a4717031
private theorem box27686_6_gram518_checked : box27686_6_gram518.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram517_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram518_run (by decide +kernel)

private def box27686_6_gram519_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram517_right.bind (run row27686Orientation.signs 6 0x923032707081807370818073))).map Grid.toRows)
private def box27686_6_gram519_run0 : Option (Grid 12) := box27686_6_gram519_run0Rows.map Grid.ofRows
private theorem box27686_6_gram519_run0_eq : (box27686_6_gram517_right.bind (run row27686Orientation.signs 6 0x923032707081807370818073)) = box27686_6_gram519_run0 := by decide +kernel

private theorem box27686_6_gram519_run : box27686_6_gram517_right.bind (run row27686Orientation.signs 6 0x923032707081807370818073) = box27686_6_gram519_run0 :=
  box27686_6_gram519_run0_eq

private def box27686_6_gram519_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram519_run0 0 0 1 10 (40359845613659) false).map Grid.toRows)
private def box27686_6_gram519_left : Option (Grid 12) := box27686_6_gram519_leftRows.map Grid.ofRows
private theorem box27686_6_gram519_left_eq : splitChild? row27686Orientation.signs box27686_6_gram519_run0 0 0 1 10 (40359845613659) false = box27686_6_gram519_left := by decide +kernel

private def box27686_6_gram519_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram519_run0 0 0 1 10 (40359845613659) true).map Grid.toRows)
private def box27686_6_gram519_right : Option (Grid 12) := box27686_6_gram519_rightRows.map Grid.ofRows
private theorem box27686_6_gram519_right_eq : splitChild? row27686Orientation.signs box27686_6_gram519_run0 0 0 1 10 (40359845613659) true = box27686_6_gram519_right := by decide +kernel

private def box27686_6_gram520_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram519_left.bind (run row27686Orientation.signs 3 0x87a175a1a471))).map Grid.toRows)
private def box27686_6_gram520_run0 : Option (Grid 12) := box27686_6_gram520_run0Rows.map Grid.ofRows
private theorem box27686_6_gram520_run0_eq : (box27686_6_gram519_left.bind (run row27686Orientation.signs 3 0x87a175a1a471)) = box27686_6_gram520_run0 := by decide +kernel

private theorem box27686_6_gram520_run : box27686_6_gram519_left.bind (run row27686Orientation.signs 3 0x87a175a1a471) = box27686_6_gram520_run0 :=
  box27686_6_gram520_run0_eq

private def box27686_6_gram520_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram520_run0 0 0 3 7 (96392489010586) false).map Grid.toRows)
private def box27686_6_gram520_left : Option (Grid 12) := box27686_6_gram520_leftRows.map Grid.ofRows
private theorem box27686_6_gram520_left_eq : splitChild? row27686Orientation.signs box27686_6_gram520_run0 0 0 3 7 (96392489010586) false = box27686_6_gram520_left := by decide +kernel

private def box27686_6_gram520_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram520_run0 0 0 3 7 (96392489010586) true).map Grid.toRows)
private def box27686_6_gram520_right : Option (Grid 12) := box27686_6_gram520_rightRows.map Grid.ofRows
private theorem box27686_6_gram520_right_eq : splitChild? row27686Orientation.signs box27686_6_gram520_run0 0 0 3 7 (96392489010586) true = box27686_6_gram520_right := by decide +kernel

private def box27686_6_gram521_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram520_left.bind (run row27686Orientation.signs 10 0x8473817363723270983080737653637270313270))).map Grid.toRows)
private def box27686_6_gram521_run0 : Option (Grid 12) := box27686_6_gram521_run0Rows.map Grid.ofRows
private theorem box27686_6_gram521_run0_eq : (box27686_6_gram520_left.bind (run row27686Orientation.signs 10 0x8473817363723270983080737653637270313270)) = box27686_6_gram521_run0 := by decide +kernel

private theorem box27686_6_gram521_run : box27686_6_gram520_left.bind (run row27686Orientation.signs 10 0x8473817363723270983080737653637270313270) = box27686_6_gram521_run0 :=
  box27686_6_gram521_run0_eq

private def box27686_6_gram521_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram521_run0 0 0 1 7 (-28594055385151) false).map Grid.toRows)
private def box27686_6_gram521_left : Option (Grid 12) := box27686_6_gram521_leftRows.map Grid.ofRows
private theorem box27686_6_gram521_left_eq : splitChild? row27686Orientation.signs box27686_6_gram521_run0 0 0 1 7 (-28594055385151) false = box27686_6_gram521_left := by decide +kernel

private def box27686_6_gram521_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram521_run0 0 0 1 7 (-28594055385151) true).map Grid.toRows)
private def box27686_6_gram521_right : Option (Grid 12) := box27686_6_gram521_rightRows.map Grid.ofRows
private theorem box27686_6_gram521_right_eq : splitChild? row27686Orientation.signs box27686_6_gram521_run0 0 0 1 7 (-28594055385151) true = box27686_6_gram521_right := by decide +kernel

private def box27686_6_gram522_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram521_left.bind (run row27686Orientation.signs 6 0x8174817387a184a1a4718490))).map Grid.toRows)
private def box27686_6_gram522_run0 : Option (Grid 12) := box27686_6_gram522_run0Rows.map Grid.ofRows
private theorem box27686_6_gram522_run0_eq : (box27686_6_gram521_left.bind (run row27686Orientation.signs 6 0x8174817387a184a1a4718490)) = box27686_6_gram522_run0 := by decide +kernel

private theorem box27686_6_gram522_run : box27686_6_gram521_left.bind (run row27686Orientation.signs 6 0x8174817387a184a1a4718490) = box27686_6_gram522_run0 :=
  box27686_6_gram522_run0_eq

def box27686_6_gram522 : Tree 12 := .close 6 0x8174817387a184a1a4718490
private theorem box27686_6_gram522_checked : box27686_6_gram522.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram521_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram522_run (by decide +kernel)

private def box27686_6_gram523_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram521_right.bind (run row27686Orientation.signs 32 0x328782b6b253b3528640b3a8b586528664a585738273a653607240815371854175418640634064a58073a65376536372607287a184a140815471537184903270527381738073765387a175a184a1a471a37153714371407175417031))).map Grid.toRows)
private def box27686_6_gram523_run0 : Option (Grid 12) := box27686_6_gram523_run0Rows.map Grid.ofRows
private theorem box27686_6_gram523_run0_eq : (box27686_6_gram521_right.bind (run row27686Orientation.signs 32 0x328782b6b253b3528640b3a8b586528664a585738273a653607240815371854175418640634064a58073a65376536372607287a184a140815471537184903270527381738073765387a175a184a1a471a37153714371407175417031)) = box27686_6_gram523_run0 := by decide +kernel

private def box27686_6_gram523_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram523_run0.bind (run row27686Orientation.signs 14 0x328782b6b253b3528640b3a8b586528664a585738273a65360724081))).map Grid.toRows)
private def box27686_6_gram523_run32 : Option (Grid 12) := box27686_6_gram523_run32Rows.map Grid.ofRows
private theorem box27686_6_gram523_run32_eq : (box27686_6_gram523_run0.bind (run row27686Orientation.signs 14 0x328782b6b253b3528640b3a8b586528664a585738273a65360724081)) = box27686_6_gram523_run32 := by decide +kernel

private theorem box27686_6_gram523_run : box27686_6_gram521_right.bind (run row27686Orientation.signs 46 0x328782b6b253b3528640b3a8b586528664a585738273a653607240815371854175418640634064a58073a65376536372607287a184a140815471537184903270527381738073765387a175a184a1a471a37153714371407175417031) = box27686_6_gram523_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x328782b6b253b3528640b3a8b586528664a585738273a653607240815371854175418640634064a58073a65376536372607287a184a140815471537184903270527381738073765387a175a184a1a471a37153714371407175417031 box27686_6_gram523_run0_eq (box27686_6_gram523_run32_eq)

def box27686_6_gram523 : Tree 12 := .close 46 0x328782b6b253b3528640b3a8b586528664a585738273a653607240815371854175418640634064a58073a65376536372607287a184a140815471537184903270527381738073765387a175a184a1a471a37153714371407175417031
private theorem box27686_6_gram523_checked : box27686_6_gram523.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram521_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram523_run (by decide +kernel)

def box27686_6_gram521 : Tree 12 := .split 10 0x8473817363723270983080737653637270313270 1 7 (-28594055385151) box27686_6_gram522 box27686_6_gram523
private theorem box27686_6_gram521_checked : box27686_6_gram521.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram520_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram521_run box27686_6_gram521_left_eq box27686_6_gram521_right_eq box27686_6_gram522_checked box27686_6_gram523_checked

private def box27686_6_gram524_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram520_right.bind (run row27686Orientation.signs 32 0xb086608480646453b062b2a1ba81ba71a2716490b190b7802180864086b996b86387608782b6b27664a5b1838273a653b062763264516370327096508640b29763876187608764a5a653504363726072763254a150a1b781a48192a0849043906370864063b996b8b398b098438764a5a974b1939783b183a65376536372a08170814081a271849032708640217376536372607287a184a154a1a48170814081645195419831903180318490327098409183b083817380737653637287a184a154a170814081849091803270b3a8a983b78384738173a0738073765363729871a371973170313270))).map Grid.toRows)
private def box27686_6_gram524_run0 : Option (Grid 12) := box27686_6_gram524_run0Rows.map Grid.ofRows
private theorem box27686_6_gram524_run0_eq : (box27686_6_gram520_right.bind (run row27686Orientation.signs 32 0xb086608480646453b062b2a1ba81ba71a2716490b190b7802180864086b996b86387608782b6b27664a5b1838273a653b062763264516370327096508640b29763876187608764a5a653504363726072763254a150a1b781a48192a0849043906370864063b996b8b398b098438764a5a974b1939783b183a65376536372a08170814081a271849032708640217376536372607287a184a154a1a48170814081645195419831903180318490327098409183b083817380737653637287a184a154a170814081849091803270b3a8a983b78384738173a0738073765363729871a371973170313270)) = box27686_6_gram524_run0 := by decide +kernel

private def box27686_6_gram524_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram524_run0.bind (run row27686Orientation.signs 32 0xb086608480646453b062b2a1ba81ba71a2716490b190b7802180864086b996b86387608782b6b27664a5b1838273a653b062763264516370327096508640b29763876187608764a5a653504363726072763254a150a1b781a48192a0849043906370864063b996b8b398b098438764a5a974b1939783b183a65376536372a08170814081a271849032708640217376536372607287a184a154a1a481708140816451954198319031))).map Grid.toRows)
private def box27686_6_gram524_run32 : Option (Grid 12) := box27686_6_gram524_run32Rows.map Grid.ofRows
private theorem box27686_6_gram524_run32_eq : (box27686_6_gram524_run0.bind (run row27686Orientation.signs 32 0xb086608480646453b062b2a1ba81ba71a2716490b190b7802180864086b996b86387608782b6b27664a5b1838273a653b062763264516370327096508640b29763876187608764a5a653504363726072763254a150a1b781a48192a0849043906370864063b996b8b398b098438764a5a974b1939783b183a65376536372a08170814081a271849032708640217376536372607287a184a154a1a481708140816451954198319031)) = box27686_6_gram524_run32 := by decide +kernel

private def box27686_6_gram524_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram524_run32.bind (run row27686Orientation.signs 32 0xb086608480646453b062b2a1ba81ba71a2716490b190b7802180864086b996b86387608782b6b27664a5b1838273a653b062763264516370327096508640b29763876187608764a5a653504363726072763254a150a1b781a48192a0849043906370864063b996b8))).map Grid.toRows)
private def box27686_6_gram524_run64 : Option (Grid 12) := box27686_6_gram524_run64Rows.map Grid.ofRows
private theorem box27686_6_gram524_run64_eq : (box27686_6_gram524_run32.bind (run row27686Orientation.signs 32 0xb086608480646453b062b2a1ba81ba71a2716490b190b7802180864086b996b86387608782b6b27664a5b1838273a653b062763264516370327096508640b29763876187608764a5a653504363726072763254a150a1b781a48192a0849043906370864063b996b8)) = box27686_6_gram524_run64 := by decide +kernel

private def box27686_6_gram524_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram524_run64.bind (run row27686Orientation.signs 20 0xb086608480646453b062b2a1ba81ba71a2716490b190b7802180864086b996b86387608782b6b276))).map Grid.toRows)
private def box27686_6_gram524_run96 : Option (Grid 12) := box27686_6_gram524_run96Rows.map Grid.ofRows
private theorem box27686_6_gram524_run96_eq : (box27686_6_gram524_run64.bind (run row27686Orientation.signs 20 0xb086608480646453b062b2a1ba81ba71a2716490b190b7802180864086b996b86387608782b6b276)) = box27686_6_gram524_run96 := by decide +kernel

private theorem box27686_6_gram524_run : box27686_6_gram520_right.bind (run row27686Orientation.signs 116 0xb086608480646453b062b2a1ba81ba71a2716490b190b7802180864086b996b86387608782b6b27664a5b1838273a653b062763264516370327096508640b29763876187608764a5a653504363726072763254a150a1b781a48192a0849043906370864063b996b8b398b098438764a5a974b1939783b183a65376536372a08170814081a271849032708640217376536372607287a184a154a1a48170814081645195419831903180318490327098409183b083817380737653637287a184a154a170814081849091803270b3a8a983b78384738173a0738073765363729871a371973170313270) = box27686_6_gram524_run96 :=
  run_from_eq row27686Orientation.signs 32 84 0xb086608480646453b062b2a1ba81ba71a2716490b190b7802180864086b996b86387608782b6b27664a5b1838273a653b062763264516370327096508640b29763876187608764a5a653504363726072763254a150a1b781a48192a0849043906370864063b996b8b398b098438764a5a974b1939783b183a65376536372a08170814081a271849032708640217376536372607287a184a154a1a48170814081645195419831903180318490327098409183b083817380737653637287a184a154a170814081849091803270b3a8a983b78384738173a0738073765363729871a371973170313270 box27686_6_gram524_run0_eq (run_from_eq row27686Orientation.signs 32 52 0xb086608480646453b062b2a1ba81ba71a2716490b190b7802180864086b996b86387608782b6b27664a5b1838273a653b062763264516370327096508640b29763876187608764a5a653504363726072763254a150a1b781a48192a0849043906370864063b996b8b398b098438764a5a974b1939783b183a65376536372a08170814081a271849032708640217376536372607287a184a154a1a481708140816451954198319031 box27686_6_gram524_run32_eq (run_from_eq row27686Orientation.signs 32 20 0xb086608480646453b062b2a1ba81ba71a2716490b190b7802180864086b996b86387608782b6b27664a5b1838273a653b062763264516370327096508640b29763876187608764a5a653504363726072763254a150a1b781a48192a0849043906370864063b996b8 box27686_6_gram524_run64_eq (box27686_6_gram524_run96_eq)))

def box27686_6_gram524 : Tree 12 := .close 116 0xb086608480646453b062b2a1ba81ba71a2716490b190b7802180864086b996b86387608782b6b27664a5b1838273a653b062763264516370327096508640b29763876187608764a5a653504363726072763254a150a1b781a48192a0849043906370864063b996b8b398b098438764a5a974b1939783b183a65376536372a08170814081a271849032708640217376536372607287a184a154a1a48170814081645195419831903180318490327098409183b083817380737653637287a184a154a170814081849091803270b3a8a983b78384738173a0738073765363729871a371973170313270
private theorem box27686_6_gram524_checked : box27686_6_gram524.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram520_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram524_run (by decide +kernel)

def box27686_6_gram520 : Tree 12 := .split 3 0x87a175a1a471 3 7 (96392489010586) box27686_6_gram521 box27686_6_gram524
private theorem box27686_6_gram520_checked : box27686_6_gram520.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram519_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram520_run box27686_6_gram520_left_eq box27686_6_gram520_right_eq box27686_6_gram521_checked box27686_6_gram524_checked

private theorem box27686_6_gram525_run : box27686_6_gram519_right.bind (run row27686Orientation.signs 0 0x0) = box27686_6_gram519_right :=
  run_from_zero row27686Orientation.signs 0 box27686_6_gram519_right

private def box27686_6_gram525_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram519_right 0 0 3 7 (96392489010586) false).map Grid.toRows)
private def box27686_6_gram525_left : Option (Grid 12) := box27686_6_gram525_leftRows.map Grid.ofRows
private theorem box27686_6_gram525_left_eq : splitChild? row27686Orientation.signs box27686_6_gram519_right 0 0 3 7 (96392489010586) false = box27686_6_gram525_left := by decide +kernel

private def box27686_6_gram525_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram519_right 0 0 3 7 (96392489010586) true).map Grid.toRows)
private def box27686_6_gram525_right : Option (Grid 12) := box27686_6_gram525_rightRows.map Grid.ofRows
private theorem box27686_6_gram525_right_eq : splitChild? row27686Orientation.signs box27686_6_gram519_right 0 0 3 7 (96392489010586) true = box27686_6_gram525_right := by decide +kernel

private def box27686_6_gram526_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram525_left.bind (run row27686Orientation.signs 1 0x9830))).map Grid.toRows)
private def box27686_6_gram526_run0 : Option (Grid 12) := box27686_6_gram526_run0Rows.map Grid.ofRows
private theorem box27686_6_gram526_run0_eq : (box27686_6_gram525_left.bind (run row27686Orientation.signs 1 0x9830)) = box27686_6_gram526_run0 := by decide +kernel

private theorem box27686_6_gram526_run : box27686_6_gram525_left.bind (run row27686Orientation.signs 1 0x9830) = box27686_6_gram526_run0 :=
  box27686_6_gram526_run0_eq

private def box27686_6_gram526_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram526_run0 0 0 1 7 (-28594055385151) false).map Grid.toRows)
private def box27686_6_gram526_left : Option (Grid 12) := box27686_6_gram526_leftRows.map Grid.ofRows
private theorem box27686_6_gram526_left_eq : splitChild? row27686Orientation.signs box27686_6_gram526_run0 0 0 1 7 (-28594055385151) false = box27686_6_gram526_left := by decide +kernel

private def box27686_6_gram526_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram526_run0 0 0 1 7 (-28594055385151) true).map Grid.toRows)
private def box27686_6_gram526_right : Option (Grid 12) := box27686_6_gram526_rightRows.map Grid.ofRows
private theorem box27686_6_gram526_right_eq : splitChild? row27686Orientation.signs box27686_6_gram526_run0 0 0 1 7 (-28594055385151) true = box27686_6_gram526_right := by decide +kernel

private def box27686_6_gram527_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram526_left.bind (run row27686Orientation.signs 23 0x98719741719491748193978391838173984387a184a1437184909180984084a743a791749783817387a1a471a371))).map Grid.toRows)
private def box27686_6_gram527_run0 : Option (Grid 12) := box27686_6_gram527_run0Rows.map Grid.ofRows
private theorem box27686_6_gram527_run0_eq : (box27686_6_gram526_left.bind (run row27686Orientation.signs 23 0x98719741719491748193978391838173984387a184a1437184909180984084a743a791749783817387a1a471a371)) = box27686_6_gram527_run0 := by decide +kernel

private theorem box27686_6_gram527_run : box27686_6_gram526_left.bind (run row27686Orientation.signs 23 0x98719741719491748193978391838173984387a184a1437184909180984084a743a791749783817387a1a471a371) = box27686_6_gram527_run0 :=
  box27686_6_gram527_run0_eq

def box27686_6_gram527 : Tree 12 := .close 23 0x98719741719491748193978391838173984387a184a1437184909180984084a743a791749783817387a1a471a371
private theorem box27686_6_gram527_checked : box27686_6_gram527.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram526_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram527_run (by decide +kernel)

private def box27686_6_gram528_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram526_right.bind (run row27686Orientation.signs 14 0x765363208473857153718490327098308073607287a175a140717031))).map Grid.toRows)
private def box27686_6_gram528_run0 : Option (Grid 12) := box27686_6_gram528_run0Rows.map Grid.ofRows
private theorem box27686_6_gram528_run0_eq : (box27686_6_gram526_right.bind (run row27686Orientation.signs 14 0x765363208473857153718490327098308073607287a175a140717031)) = box27686_6_gram528_run0 := by decide +kernel

private theorem box27686_6_gram528_run : box27686_6_gram526_right.bind (run row27686Orientation.signs 14 0x765363208473857153718490327098308073607287a175a140717031) = box27686_6_gram528_run0 :=
  box27686_6_gram528_run0_eq

private def box27686_6_gram528_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram528_run0 0 0 1 10 (52125635842167) false).map Grid.toRows)
private def box27686_6_gram528_left : Option (Grid 12) := box27686_6_gram528_leftRows.map Grid.ofRows
private theorem box27686_6_gram528_left_eq : splitChild? row27686Orientation.signs box27686_6_gram528_run0 0 0 1 10 (52125635842167) false = box27686_6_gram528_left := by decide +kernel

private def box27686_6_gram528_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram528_run0 0 0 1 10 (52125635842167) true).map Grid.toRows)
private def box27686_6_gram528_right : Option (Grid 12) := box27686_6_gram528_rightRows.map Grid.ofRows
private theorem box27686_6_gram528_right_eq : splitChild? row27686Orientation.signs box27686_6_gram528_run0 0 0 1 10 (52125635842167) true = box27686_6_gram528_right := by decide +kernel

private def box27686_6_gram529_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram528_left.bind (run row27686Orientation.signs 32 0x98b68673965363527632954196b8638752868265918376329840864063a864a5a68582735273a65376536372607285a184a14081537164519180864064a561a5a6858573817380737653607287a185a175a184a154a1a471a371))).map Grid.toRows)
private def box27686_6_gram529_run0 : Option (Grid 12) := box27686_6_gram529_run0Rows.map Grid.ofRows
private theorem box27686_6_gram529_run0_eq : (box27686_6_gram528_left.bind (run row27686Orientation.signs 32 0x98b68673965363527632954196b8638752868265918376329840864063a864a5a68582735273a65376536372607285a184a14081537164519180864064a561a5a6858573817380737653607287a185a175a184a154a1a471a371)) = box27686_6_gram529_run0 := by decide +kernel

private def box27686_6_gram529_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram529_run0.bind (run row27686Orientation.signs 13 0x98b68673965363527632954196b8638752868265918376329840))).map Grid.toRows)
private def box27686_6_gram529_run32 : Option (Grid 12) := box27686_6_gram529_run32Rows.map Grid.ofRows
private theorem box27686_6_gram529_run32_eq : (box27686_6_gram529_run0.bind (run row27686Orientation.signs 13 0x98b68673965363527632954196b8638752868265918376329840)) = box27686_6_gram529_run32 := by decide +kernel

private theorem box27686_6_gram529_run : box27686_6_gram528_left.bind (run row27686Orientation.signs 45 0x98b68673965363527632954196b8638752868265918376329840864063a864a5a68582735273a65376536372607285a184a14081537164519180864064a561a5a6858573817380737653607287a185a175a184a154a1a471a371) = box27686_6_gram529_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x98b68673965363527632954196b8638752868265918376329840864063a864a5a68582735273a65376536372607285a184a14081537164519180864064a561a5a6858573817380737653607287a185a175a184a154a1a471a371 box27686_6_gram529_run0_eq (box27686_6_gram529_run32_eq)

def box27686_6_gram529 : Tree 12 := .close 45 0x98b68673965363527632954196b8638752868265918376329840864063a864a5a68582735273a65376536372607285a184a14081537164519180864064a561a5a6858573817380737653607287a185a175a184a154a1a471a371
private theorem box27686_6_gram529_checked : box27686_6_gram529.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram528_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram529_run (by decide +kernel)

private def box27686_6_gram530_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram528_right.bind (run row27686Orientation.signs 32 0x706276816081618760876175763263a8a653765363528640632064a5a68552738073607287a185a184a1408154715371645161a5a68585738173765387a185a175a184a154a1a471a371))).map Grid.toRows)
private def box27686_6_gram530_run0 : Option (Grid 12) := box27686_6_gram530_run0Rows.map Grid.ofRows
private theorem box27686_6_gram530_run0_eq : (box27686_6_gram528_right.bind (run row27686Orientation.signs 32 0x706276816081618760876175763263a8a653765363528640632064a5a68552738073607287a185a184a1408154715371645161a5a68585738173765387a185a175a184a154a1a471a371)) = box27686_6_gram530_run0 := by decide +kernel

private def box27686_6_gram530_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram530_run0.bind (run row27686Orientation.signs 5 0x70627681608161876087))).map Grid.toRows)
private def box27686_6_gram530_run32 : Option (Grid 12) := box27686_6_gram530_run32Rows.map Grid.ofRows
private theorem box27686_6_gram530_run32_eq : (box27686_6_gram530_run0.bind (run row27686Orientation.signs 5 0x70627681608161876087)) = box27686_6_gram530_run32 := by decide +kernel

private theorem box27686_6_gram530_run : box27686_6_gram528_right.bind (run row27686Orientation.signs 37 0x706276816081618760876175763263a8a653765363528640632064a5a68552738073607287a185a184a1408154715371645161a5a68585738173765387a185a175a184a154a1a471a371) = box27686_6_gram530_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x706276816081618760876175763263a8a653765363528640632064a5a68552738073607287a185a184a1408154715371645161a5a68585738173765387a185a175a184a154a1a471a371 box27686_6_gram530_run0_eq (box27686_6_gram530_run32_eq)

def box27686_6_gram530 : Tree 12 := .close 37 0x706276816081618760876175763263a8a653765363528640632064a5a68552738073607287a185a184a1408154715371645161a5a68585738173765387a185a175a184a154a1a471a371
private theorem box27686_6_gram530_checked : box27686_6_gram530.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram528_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram530_run (by decide +kernel)

def box27686_6_gram528 : Tree 12 := .split 14 0x765363208473857153718490327098308073607287a175a140717031 1 10 (52125635842167) box27686_6_gram529 box27686_6_gram530
private theorem box27686_6_gram528_checked : box27686_6_gram528.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram526_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram528_run box27686_6_gram528_left_eq box27686_6_gram528_right_eq box27686_6_gram529_checked box27686_6_gram530_checked

def box27686_6_gram526 : Tree 12 := .split 1 0x9830 1 7 (-28594055385151) box27686_6_gram527 box27686_6_gram528
private theorem box27686_6_gram526_checked : box27686_6_gram526.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram525_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram526_run box27686_6_gram526_left_eq box27686_6_gram526_right_eq box27686_6_gram527_checked box27686_6_gram528_checked

private def box27686_6_gram531_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram525_right.bind (run row27686Orientation.signs 12 0x918384739830b7838173807387a191809830817380737031))).map Grid.toRows)
private def box27686_6_gram531_run0 : Option (Grid 12) := box27686_6_gram531_run0Rows.map Grid.ofRows
private theorem box27686_6_gram531_run0_eq : (box27686_6_gram525_right.bind (run row27686Orientation.signs 12 0x918384739830b7838173807387a191809830817380737031)) = box27686_6_gram531_run0 := by decide +kernel

private theorem box27686_6_gram531_run : box27686_6_gram525_right.bind (run row27686Orientation.signs 12 0x918384739830b7838173807387a191809830817380737031) = box27686_6_gram531_run0 :=
  box27686_6_gram531_run0_eq

private def box27686_6_gram531_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram531_run0 0 0 1 7 (-28594055385151) false).map Grid.toRows)
private def box27686_6_gram531_left : Option (Grid 12) := box27686_6_gram531_leftRows.map Grid.ofRows
private theorem box27686_6_gram531_left_eq : splitChild? row27686Orientation.signs box27686_6_gram531_run0 0 0 1 7 (-28594055385151) false = box27686_6_gram531_left := by decide +kernel

private def box27686_6_gram531_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram531_run0 0 0 1 7 (-28594055385151) true).map Grid.toRows)
private def box27686_6_gram531_right : Option (Grid 12) := box27686_6_gram531_rightRows.map Grid.ofRows
private theorem box27686_6_gram531_right_eq : splitChild? row27686Orientation.signs box27686_6_gram531_run0 0 0 1 7 (-28594055385151) true = box27686_6_gram531_right := by decide +kernel

private def box27686_6_gram532_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram531_left.bind (run row27686Orientation.signs 13 0x987197419174817497839183817387a184a19871a47197418490))).map Grid.toRows)
private def box27686_6_gram532_run0 : Option (Grid 12) := box27686_6_gram532_run0Rows.map Grid.ofRows
private theorem box27686_6_gram532_run0_eq : (box27686_6_gram531_left.bind (run row27686Orientation.signs 13 0x987197419174817497839183817387a184a19871a47197418490)) = box27686_6_gram532_run0 := by decide +kernel

private theorem box27686_6_gram532_run : box27686_6_gram531_left.bind (run row27686Orientation.signs 13 0x987197419174817497839183817387a184a19871a47197418490) = box27686_6_gram532_run0 :=
  box27686_6_gram532_run0_eq

def box27686_6_gram532 : Tree 12 := .close 13 0x987197419174817497839183817387a184a19871a47197418490
private theorem box27686_6_gram532_checked : box27686_6_gram532.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram531_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram532_run (by decide +kernel)

private def box27686_6_gram533_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram531_right.bind (run row27686Orientation.signs 27 0x765360726320765360726320b183b083217376536372607240818571537184903270b3a8a073807375a184a1a471a371437197317031))).map Grid.toRows)
private def box27686_6_gram533_run0 : Option (Grid 12) := box27686_6_gram533_run0Rows.map Grid.ofRows
private theorem box27686_6_gram533_run0_eq : (box27686_6_gram531_right.bind (run row27686Orientation.signs 27 0x765360726320765360726320b183b083217376536372607240818571537184903270b3a8a073807375a184a1a471a371437197317031)) = box27686_6_gram533_run0 := by decide +kernel

private theorem box27686_6_gram533_run : box27686_6_gram531_right.bind (run row27686Orientation.signs 27 0x765360726320765360726320b183b083217376536372607240818571537184903270b3a8a073807375a184a1a471a371437197317031) = box27686_6_gram533_run0 :=
  box27686_6_gram533_run0_eq

private def box27686_6_gram533_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram533_run0 0 0 1 10 (52125635842167) false).map Grid.toRows)
private def box27686_6_gram533_left : Option (Grid 12) := box27686_6_gram533_leftRows.map Grid.ofRows
private theorem box27686_6_gram533_left_eq : splitChild? row27686Orientation.signs box27686_6_gram533_run0 0 0 1 10 (52125635842167) false = box27686_6_gram533_left := by decide +kernel

private def box27686_6_gram533_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram533_run0 0 0 1 10 (52125635842167) true).map Grid.toRows)
private def box27686_6_gram533_right : Option (Grid 12) := box27686_6_gram533_rightRows.map Grid.ofRows
private theorem box27686_6_gram533_right_eq : splitChild? row27686Orientation.signs box27686_6_gram533_run0 0 0 1 10 (52125635842167) true = box27686_6_gram533_right := by decide +kernel

private def box27686_6_gram534_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram533_left.bind (run row27686Orientation.signs 32 0xb094b493b362b062b28182714390b190b480b180218063703270b25060b8b398b09863874387218782b6b586528680736072b062763287a184a150a17081408190318490637032709840864063b960a996b8b398b29764a5a685a97497839183857382735273817380735073a65376536372607287a185a184a1b781a081708140815371645198319731903192a084909840864064a561a5a685a974b193a9839783918385738173a0738073a6537653607287a185a175a184a154a1a081a471a371a2716320))).map Grid.toRows)
private def box27686_6_gram534_run0 : Option (Grid 12) := box27686_6_gram534_run0Rows.map Grid.ofRows
private theorem box27686_6_gram534_run0_eq : (box27686_6_gram533_left.bind (run row27686Orientation.signs 32 0xb094b493b362b062b28182714390b190b480b180218063703270b25060b8b398b09863874387218782b6b586528680736072b062763287a184a150a17081408190318490637032709840864063b960a996b8b398b29764a5a685a97497839183857382735273817380735073a65376536372607287a185a184a1b781a081708140815371645198319731903192a084909840864064a561a5a685a974b193a9839783918385738173a0738073a6537653607287a185a175a184a154a1a081a471a371a2716320)) = box27686_6_gram534_run0 := by decide +kernel

private def box27686_6_gram534_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram534_run0.bind (run row27686Orientation.signs 32 0xb094b493b362b062b28182714390b190b480b180218063703270b25060b8b398b09863874387218782b6b586528680736072b062763287a184a150a17081408190318490637032709840864063b960a996b8b398b29764a5a685a97497839183857382735273817380735073a65376536372607287a185a184a1b781a0817081408153716451))).map Grid.toRows)
private def box27686_6_gram534_run32 : Option (Grid 12) := box27686_6_gram534_run32Rows.map Grid.ofRows
private theorem box27686_6_gram534_run32_eq : (box27686_6_gram534_run0.bind (run row27686Orientation.signs 32 0xb094b493b362b062b28182714390b190b480b180218063703270b25060b8b398b09863874387218782b6b586528680736072b062763287a184a150a17081408190318490637032709840864063b960a996b8b398b29764a5a685a97497839183857382735273817380735073a65376536372607287a185a184a1b781a0817081408153716451)) = box27686_6_gram534_run32 := by decide +kernel

private def box27686_6_gram534_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram534_run32.bind (run row27686Orientation.signs 32 0xb094b493b362b062b28182714390b190b480b180218063703270b25060b8b398b09863874387218782b6b586528680736072b062763287a184a150a170814081903184906370))).map Grid.toRows)
private def box27686_6_gram534_run64 : Option (Grid 12) := box27686_6_gram534_run64Rows.map Grid.ofRows
private theorem box27686_6_gram534_run64_eq : (box27686_6_gram534_run32.bind (run row27686Orientation.signs 32 0xb094b493b362b062b28182714390b190b480b180218063703270b25060b8b398b09863874387218782b6b586528680736072b062763287a184a150a170814081903184906370)) = box27686_6_gram534_run64 := by decide +kernel

private def box27686_6_gram534_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram534_run64.bind (run row27686Orientation.signs 3 0xb094b493b362))).map Grid.toRows)
private def box27686_6_gram534_run96 : Option (Grid 12) := box27686_6_gram534_run96Rows.map Grid.ofRows
private theorem box27686_6_gram534_run96_eq : (box27686_6_gram534_run64.bind (run row27686Orientation.signs 3 0xb094b493b362)) = box27686_6_gram534_run96 := by decide +kernel

private theorem box27686_6_gram534_run : box27686_6_gram533_left.bind (run row27686Orientation.signs 99 0xb094b493b362b062b28182714390b190b480b180218063703270b25060b8b398b09863874387218782b6b586528680736072b062763287a184a150a17081408190318490637032709840864063b960a996b8b398b29764a5a685a97497839183857382735273817380735073a65376536372607287a185a184a1b781a081708140815371645198319731903192a084909840864064a561a5a685a974b193a9839783918385738173a0738073a6537653607287a185a175a184a154a1a081a471a371a2716320) = box27686_6_gram534_run96 :=
  run_from_eq row27686Orientation.signs 32 67 0xb094b493b362b062b28182714390b190b480b180218063703270b25060b8b398b09863874387218782b6b586528680736072b062763287a184a150a17081408190318490637032709840864063b960a996b8b398b29764a5a685a97497839183857382735273817380735073a65376536372607287a185a184a1b781a081708140815371645198319731903192a084909840864064a561a5a685a974b193a9839783918385738173a0738073a6537653607287a185a175a184a154a1a081a471a371a2716320 box27686_6_gram534_run0_eq (run_from_eq row27686Orientation.signs 32 35 0xb094b493b362b062b28182714390b190b480b180218063703270b25060b8b398b09863874387218782b6b586528680736072b062763287a184a150a17081408190318490637032709840864063b960a996b8b398b29764a5a685a97497839183857382735273817380735073a65376536372607287a185a184a1b781a0817081408153716451 box27686_6_gram534_run32_eq (run_from_eq row27686Orientation.signs 32 3 0xb094b493b362b062b28182714390b190b480b180218063703270b25060b8b398b09863874387218782b6b586528680736072b062763287a184a150a170814081903184906370 box27686_6_gram534_run64_eq (box27686_6_gram534_run96_eq)))

def box27686_6_gram534 : Tree 12 := .close 99 0xb094b493b362b062b28182714390b190b480b180218063703270b25060b8b398b09863874387218782b6b586528680736072b062763287a184a150a17081408190318490637032709840864063b960a996b8b398b29764a5a685a97497839183857382735273817380735073a65376536372607287a185a184a1b781a081708140815371645198319731903192a084909840864064a561a5a685a974b193a9839783918385738173a0738073a6537653607287a185a175a184a154a1a081a471a371a2716320
private theorem box27686_6_gram534_checked : box27686_6_gram534.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram533_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram534_run (by decide +kernel)

private def box27686_6_gram535_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram533_right.bind (run row27686Orientation.signs 32 0x80646493807396536372607270627632768160816451631096b8638761876087867561757632634063a864a5a690849060a996b8a9749783607287a19840864064a5a6537653607284a1a081408154715371645195418490632061a5a685a9838573817380737653607287a185a175a184a154a1a471a3716320))).map Grid.toRows)
private def box27686_6_gram535_run0 : Option (Grid 12) := box27686_6_gram535_run0Rows.map Grid.ofRows
private theorem box27686_6_gram535_run0_eq : (box27686_6_gram533_right.bind (run row27686Orientation.signs 32 0x80646493807396536372607270627632768160816451631096b8638761876087867561757632634063a864a5a690849060a996b8a9749783607287a19840864064a5a6537653607284a1a081408154715371645195418490632061a5a685a9838573817380737653607287a185a175a184a154a1a471a3716320)) = box27686_6_gram535_run0 := by decide +kernel

private def box27686_6_gram535_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram535_run0.bind (run row27686Orientation.signs 29 0x80646493807396536372607270627632768160816451631096b8638761876087867561757632634063a864a5a690849060a996b8a97497836072))).map Grid.toRows)
private def box27686_6_gram535_run32 : Option (Grid 12) := box27686_6_gram535_run32Rows.map Grid.ofRows
private theorem box27686_6_gram535_run32_eq : (box27686_6_gram535_run0.bind (run row27686Orientation.signs 29 0x80646493807396536372607270627632768160816451631096b8638761876087867561757632634063a864a5a690849060a996b8a97497836072)) = box27686_6_gram535_run32 := by decide +kernel

private theorem box27686_6_gram535_run : box27686_6_gram533_right.bind (run row27686Orientation.signs 61 0x80646493807396536372607270627632768160816451631096b8638761876087867561757632634063a864a5a690849060a996b8a9749783607287a19840864064a5a6537653607284a1a081408154715371645195418490632061a5a685a9838573817380737653607287a185a175a184a154a1a471a3716320) = box27686_6_gram535_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x80646493807396536372607270627632768160816451631096b8638761876087867561757632634063a864a5a690849060a996b8a9749783607287a19840864064a5a6537653607284a1a081408154715371645195418490632061a5a685a9838573817380737653607287a185a175a184a154a1a471a3716320 box27686_6_gram535_run0_eq (box27686_6_gram535_run32_eq)

def box27686_6_gram535 : Tree 12 := .close 61 0x80646493807396536372607270627632768160816451631096b8638761876087867561757632634063a864a5a690849060a996b8a9749783607287a19840864064a5a6537653607284a1a081408154715371645195418490632061a5a685a9838573817380737653607287a185a175a184a154a1a471a3716320
private theorem box27686_6_gram535_checked : box27686_6_gram535.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram533_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram535_run (by decide +kernel)

def box27686_6_gram533 : Tree 12 := .split 27 0x765360726320765360726320b183b083217376536372607240818571537184903270b3a8a073807375a184a1a471a371437197317031 1 10 (52125635842167) box27686_6_gram534 box27686_6_gram535
private theorem box27686_6_gram533_checked : box27686_6_gram533.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram531_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram533_run box27686_6_gram533_left_eq box27686_6_gram533_right_eq box27686_6_gram534_checked box27686_6_gram535_checked

def box27686_6_gram531 : Tree 12 := .split 12 0x918384739830b7838173807387a191809830817380737031 1 7 (-28594055385151) box27686_6_gram532 box27686_6_gram533
private theorem box27686_6_gram531_checked : box27686_6_gram531.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram525_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram531_run box27686_6_gram531_left_eq box27686_6_gram531_right_eq box27686_6_gram532_checked box27686_6_gram533_checked

def box27686_6_gram525 : Tree 12 := .split 0 0x0 3 7 (96392489010586) box27686_6_gram526 box27686_6_gram531
private theorem box27686_6_gram525_checked : box27686_6_gram525.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram519_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram525_run box27686_6_gram525_left_eq box27686_6_gram525_right_eq box27686_6_gram526_checked box27686_6_gram531_checked

def box27686_6_gram519 : Tree 12 := .split 6 0x923032707081807370818073 1 10 (40359845613659) box27686_6_gram520 box27686_6_gram525
private theorem box27686_6_gram519_checked : box27686_6_gram519.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram517_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram519_run box27686_6_gram519_left_eq box27686_6_gram519_right_eq box27686_6_gram520_checked box27686_6_gram525_checked

def box27686_6_gram517 : Tree 12 := .split 2 0x84934371 1 7 (-40359845613659) box27686_6_gram518 box27686_6_gram519
theorem box27686_6_gram517_checked : box27686_6_gram517.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram499_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram517_run box27686_6_gram517_left_eq box27686_6_gram517_right_eq box27686_6_gram518_checked box27686_6_gram519_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
