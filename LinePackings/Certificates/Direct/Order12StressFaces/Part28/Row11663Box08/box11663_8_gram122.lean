module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box08.Bounds

/-! # Gram checks for row 11663 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11663_8_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_8_gram30_right.bind (run row11663Orientation.signs 6 0x908393b67263a3b763b7b263))).map Grid.toRows)
private def box11663_8_gram122_run0 : Option (Grid 12) := box11663_8_gram122_run0Rows.map Grid.ofRows
private theorem box11663_8_gram122_run0_eq : (box11663_8_gram30_right.bind (run row11663Orientation.signs 6 0x908393b67263a3b763b7b263)) = box11663_8_gram122_run0 := by decide +kernel

private theorem box11663_8_gram122_run : box11663_8_gram30_right.bind (run row11663Orientation.signs 6 0x908393b67263a3b763b7b263) = box11663_8_gram122_run0 :=
  box11663_8_gram122_run0_eq

private def box11663_8_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_8_gram122_run0 0 0 0 11 (134123476592726) false).map Grid.toRows)
private def box11663_8_gram122_left : Option (Grid 12) := box11663_8_gram122_leftRows.map Grid.ofRows
private theorem box11663_8_gram122_left_eq : splitChild? row11663Orientation.signs box11663_8_gram122_run0 0 0 0 11 (134123476592726) false = box11663_8_gram122_left := by decide +kernel

private def box11663_8_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_8_gram122_run0 0 0 0 11 (134123476592726) true).map Grid.toRows)
private def box11663_8_gram122_right : Option (Grid 12) := box11663_8_gram122_rightRows.map Grid.ofRows
private theorem box11663_8_gram122_right_eq : splitChild? row11663Orientation.signs box11663_8_gram122_run0 0 0 0 11 (134123476592726) true = box11663_8_gram122_right := by decide +kernel

private theorem box11663_8_gram123_run : box11663_8_gram122_left.bind (run row11663Orientation.signs 0 0x0) = box11663_8_gram122_left :=
  run_from_zero row11663Orientation.signs 0 box11663_8_gram122_left

private def box11663_8_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_8_gram122_left 0 0 8 11 (-66830534750215) false).map Grid.toRows)
private def box11663_8_gram123_left : Option (Grid 12) := box11663_8_gram123_leftRows.map Grid.ofRows
private theorem box11663_8_gram123_left_eq : splitChild? row11663Orientation.signs box11663_8_gram122_left 0 0 8 11 (-66830534750215) false = box11663_8_gram123_left := by decide +kernel

private def box11663_8_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_8_gram122_left 0 0 8 11 (-66830534750215) true).map Grid.toRows)
private def box11663_8_gram123_right : Option (Grid 12) := box11663_8_gram123_rightRows.map Grid.ofRows
private theorem box11663_8_gram123_right_eq : splitChild? row11663Orientation.signs box11663_8_gram122_left 0 0 8 11 (-66830534750215) true = box11663_8_gram123_right := by decide +kernel

private def box11663_8_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_8_gram123_left.bind (run row11663Orientation.signs 32 0x91b86098b376a18370838073716321636132603276b032b061702130619887b381b370b3609892b6b286b376708380739132603276b082b032b0b830b1302130a3b892b8609892b690b6b286b37687b370b370838073603276b082b032b0b8306098b286b37687b370b370838073603276b082b032b0b286b37687b370b3603276b082b032b0b8306098b286b37670838073603276b082b032b0b28687b370b3603282b032b0b286b37676b082b0b260b830609890b67083a07380736032326096b8a3b860b8609890b687b370b36032b3803260b83096b882b6b083b863))).map Grid.toRows)
private def box11663_8_gram124_run0 : Option (Grid 12) := box11663_8_gram124_run0Rows.map Grid.ofRows
private theorem box11663_8_gram124_run0_eq : (box11663_8_gram123_left.bind (run row11663Orientation.signs 32 0x91b86098b376a18370838073716321636132603276b032b061702130619887b381b370b3609892b6b286b376708380739132603276b082b032b0b830b1302130a3b892b8609892b690b6b286b37687b370b370838073603276b082b032b0b8306098b286b37687b370b370838073603276b082b032b0b286b37687b370b3603276b082b032b0b8306098b286b37670838073603276b082b032b0b28687b370b3603282b032b0b286b37676b082b0b260b830609890b67083a07380736032326096b8a3b860b8609890b687b370b36032b3803260b83096b882b6b083b863)) = box11663_8_gram124_run0 := by decide +kernel

private def box11663_8_gram124_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_8_gram124_run0.bind (run row11663Orientation.signs 32 0x91b86098b376a18370838073716321636132603276b032b061702130619887b381b370b3609892b6b286b376708380739132603276b082b032b0b830b1302130a3b892b8609892b690b6b286b37687b370b370838073603276b082b032b0b8306098b286b37687b370b370838073603276b082b032b0b286b37687b370b3603276b082b032b0b8306098b286b37670838073603276b082b032b0b28687b3))).map Grid.toRows)
private def box11663_8_gram124_run32 : Option (Grid 12) := box11663_8_gram124_run32Rows.map Grid.ofRows
private theorem box11663_8_gram124_run32_eq : (box11663_8_gram124_run0.bind (run row11663Orientation.signs 32 0x91b86098b376a18370838073716321636132603276b032b061702130619887b381b370b3609892b6b286b376708380739132603276b082b032b0b830b1302130a3b892b8609892b690b6b286b37687b370b370838073603276b082b032b0b8306098b286b37687b370b370838073603276b082b032b0b286b37687b370b3603276b082b032b0b8306098b286b37670838073603276b082b032b0b28687b3)) = box11663_8_gram124_run32 := by decide +kernel

private def box11663_8_gram124_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_8_gram124_run32.bind (run row11663Orientation.signs 32 0x91b86098b376a18370838073716321636132603276b032b061702130619887b381b370b3609892b6b286b376708380739132603276b082b032b0b830b1302130a3b892b8609892b690b6b286b37687b370b370838073603276b082b032b0))).map Grid.toRows)
private def box11663_8_gram124_run64 : Option (Grid 12) := box11663_8_gram124_run64Rows.map Grid.ofRows
private theorem box11663_8_gram124_run64_eq : (box11663_8_gram124_run32.bind (run row11663Orientation.signs 32 0x91b86098b376a18370838073716321636132603276b032b061702130619887b381b370b3609892b6b286b376708380739132603276b082b032b0b830b1302130a3b892b8609892b690b6b286b37687b370b370838073603276b082b032b0)) = box11663_8_gram124_run64 := by decide +kernel

private def box11663_8_gram124_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_8_gram124_run64.bind (run row11663Orientation.signs 15 0x91b86098b376a18370838073716321636132603276b032b0617021306198))).map Grid.toRows)
private def box11663_8_gram124_run96 : Option (Grid 12) := box11663_8_gram124_run96Rows.map Grid.ofRows
private theorem box11663_8_gram124_run96_eq : (box11663_8_gram124_run64.bind (run row11663Orientation.signs 15 0x91b86098b376a18370838073716321636132603276b032b0617021306198)) = box11663_8_gram124_run96 := by decide +kernel

private theorem box11663_8_gram124_run : box11663_8_gram123_left.bind (run row11663Orientation.signs 111 0x91b86098b376a18370838073716321636132603276b032b061702130619887b381b370b3609892b6b286b376708380739132603276b082b032b0b830b1302130a3b892b8609892b690b6b286b37687b370b370838073603276b082b032b0b8306098b286b37687b370b370838073603276b082b032b0b286b37687b370b3603276b082b032b0b8306098b286b37670838073603276b082b032b0b28687b370b3603282b032b0b286b37676b082b0b260b830609890b67083a07380736032326096b8a3b860b8609890b687b370b36032b3803260b83096b882b6b083b863) = box11663_8_gram124_run96 :=
  run_from_eq row11663Orientation.signs 32 79 0x91b86098b376a18370838073716321636132603276b032b061702130619887b381b370b3609892b6b286b376708380739132603276b082b032b0b830b1302130a3b892b8609892b690b6b286b37687b370b370838073603276b082b032b0b8306098b286b37687b370b370838073603276b082b032b0b286b37687b370b3603276b082b032b0b8306098b286b37670838073603276b082b032b0b28687b370b3603282b032b0b286b37676b082b0b260b830609890b67083a07380736032326096b8a3b860b8609890b687b370b36032b3803260b83096b882b6b083b863 box11663_8_gram124_run0_eq (run_from_eq row11663Orientation.signs 32 47 0x91b86098b376a18370838073716321636132603276b032b061702130619887b381b370b3609892b6b286b376708380739132603276b082b032b0b830b1302130a3b892b8609892b690b6b286b37687b370b370838073603276b082b032b0b8306098b286b37687b370b370838073603276b082b032b0b286b37687b370b3603276b082b032b0b8306098b286b37670838073603276b082b032b0b28687b3 box11663_8_gram124_run32_eq (run_from_eq row11663Orientation.signs 32 15 0x91b86098b376a18370838073716321636132603276b032b061702130619887b381b370b3609892b6b286b376708380739132603276b082b032b0b830b1302130a3b892b8609892b690b6b286b37687b370b370838073603276b082b032b0 box11663_8_gram124_run64_eq (box11663_8_gram124_run96_eq)))

private def box11663_8_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_8_gram124_run96 0 0 8 11 (-84898407940891) false).map Grid.toRows)
private def box11663_8_gram124_left : Option (Grid 12) := box11663_8_gram124_leftRows.map Grid.ofRows
private theorem box11663_8_gram124_left_eq : splitChild? row11663Orientation.signs box11663_8_gram124_run96 0 0 8 11 (-84898407940891) false = box11663_8_gram124_left := by decide +kernel

private def box11663_8_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_8_gram124_run96 0 0 8 11 (-84898407940891) true).map Grid.toRows)
private def box11663_8_gram124_right : Option (Grid 12) := box11663_8_gram124_rightRows.map Grid.ofRows
private theorem box11663_8_gram124_right_eq : splitChild? row11663Orientation.signs box11663_8_gram124_run96 0 0 8 11 (-84898407940891) true = box11663_8_gram124_right := by decide +kernel

private def box11663_8_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_8_gram124_left.bind (run row11663Orientation.signs 1 0xb083))).map Grid.toRows)
private def box11663_8_gram125_run0 : Option (Grid 12) := box11663_8_gram125_run0Rows.map Grid.ofRows
private theorem box11663_8_gram125_run0_eq : (box11663_8_gram124_left.bind (run row11663Orientation.signs 1 0xb083)) = box11663_8_gram125_run0 := by decide +kernel

private theorem box11663_8_gram125_run : box11663_8_gram124_left.bind (run row11663Orientation.signs 1 0xb083) = box11663_8_gram125_run0 :=
  box11663_8_gram125_run0_eq

def box11663_8_gram125 : Tree 12 := .close 1 0xb083
private theorem box11663_8_gram125_checked : box11663_8_gram125.checkToFrom row11663Orientation.signs (fun _ => false) box11663_8_gram124_left = true :=
  Tree.checkToFrom_close_eq box11663_8_gram125_run (by decide +kernel)

private def box11663_8_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_8_gram124_right.bind (run row11663Orientation.signs 32 0x4293425343929342436132b064206198609853a790b6b2869286b37642a581b342938073406361326032a271436190414031752176b082b072b032b0a49093806430b1302130431060b8619890b680b6b2869286b376519487b381b370b364934093a1837083716321634063a092643261326032a07143614031432176b082b032b09380b130213091b860b8619890b680b6b2869286b37642a587b381b370b36493a293a18390837083716321639382643261326032436176b082b032b0b130213064b996b8a3b893b892b860b86198b2869286b37642a587b381b370b34293613260324391a27176b082b072b032b0b280b1302130))).map Grid.toRows)
private def box11663_8_gram126_run0 : Option (Grid 12) := box11663_8_gram126_run0Rows.map Grid.ofRows
private theorem box11663_8_gram126_run0_eq : (box11663_8_gram124_right.bind (run row11663Orientation.signs 32 0x4293425343929342436132b064206198609853a790b6b2869286b37642a581b342938073406361326032a271436190414031752176b082b072b032b0a49093806430b1302130431060b8619890b680b6b2869286b376519487b381b370b364934093a1837083716321634063a092643261326032a07143614031432176b082b032b09380b130213091b860b8619890b680b6b2869286b37642a587b381b370b36493a293a18390837083716321639382643261326032436176b082b032b0b130213064b996b8a3b893b892b860b86198b2869286b37642a587b381b370b34293613260324391a27176b082b072b032b0b280b1302130)) = box11663_8_gram126_run0 := by decide +kernel

private def box11663_8_gram126_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_8_gram126_run0.bind (run row11663Orientation.signs 32 0x4293425343929342436132b064206198609853a790b6b2869286b37642a581b342938073406361326032a271436190414031752176b082b072b032b0a49093806430b1302130431060b8619890b680b6b2869286b376519487b381b370b364934093a1837083716321634063a092643261326032a07143614031432176b082b032b09380b130213091b860b8619890b680b6b2869286b37642a587b381b370b36493a293a18390837083716321639382643261326032))).map Grid.toRows)
private def box11663_8_gram126_run32 : Option (Grid 12) := box11663_8_gram126_run32Rows.map Grid.ofRows
private theorem box11663_8_gram126_run32_eq : (box11663_8_gram126_run0.bind (run row11663Orientation.signs 32 0x4293425343929342436132b064206198609853a790b6b2869286b37642a581b342938073406361326032a271436190414031752176b082b072b032b0a49093806430b1302130431060b8619890b680b6b2869286b376519487b381b370b364934093a1837083716321634063a092643261326032a07143614031432176b082b032b09380b130213091b860b8619890b680b6b2869286b37642a587b381b370b36493a293a18390837083716321639382643261326032)) = box11663_8_gram126_run32 := by decide +kernel

private def box11663_8_gram126_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_8_gram126_run32.bind (run row11663Orientation.signs 32 0x4293425343929342436132b064206198609853a790b6b2869286b37642a581b342938073406361326032a271436190414031752176b082b072b032b0a49093806430b1302130431060b8619890b680b6b2869286b376519487b381b370b364934093a1837083716321634063a092643261326032a071))).map Grid.toRows)
private def box11663_8_gram126_run64 : Option (Grid 12) := box11663_8_gram126_run64Rows.map Grid.ofRows
private theorem box11663_8_gram126_run64_eq : (box11663_8_gram126_run32.bind (run row11663Orientation.signs 32 0x4293425343929342436132b064206198609853a790b6b2869286b37642a581b342938073406361326032a271436190414031752176b082b072b032b0a49093806430b1302130431060b8619890b680b6b2869286b376519487b381b370b364934093a1837083716321634063a092643261326032a071)) = box11663_8_gram126_run64 := by decide +kernel

private def box11663_8_gram126_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_8_gram126_run64.bind (run row11663Orientation.signs 27 0x4293425343929342436132b064206198609853a790b6b2869286b37642a581b342938073406361326032a271436190414031752176b0))).map Grid.toRows)
private def box11663_8_gram126_run96 : Option (Grid 12) := box11663_8_gram126_run96Rows.map Grid.ofRows
private theorem box11663_8_gram126_run96_eq : (box11663_8_gram126_run64.bind (run row11663Orientation.signs 27 0x4293425343929342436132b064206198609853a790b6b2869286b37642a581b342938073406361326032a271436190414031752176b0)) = box11663_8_gram126_run96 := by decide +kernel

private theorem box11663_8_gram126_run : box11663_8_gram124_right.bind (run row11663Orientation.signs 123 0x4293425343929342436132b064206198609853a790b6b2869286b37642a581b342938073406361326032a271436190414031752176b082b072b032b0a49093806430b1302130431060b8619890b680b6b2869286b376519487b381b370b364934093a1837083716321634063a092643261326032a07143614031432176b082b032b09380b130213091b860b8619890b680b6b2869286b37642a587b381b370b36493a293a18390837083716321639382643261326032436176b082b032b0b130213064b996b8a3b893b892b860b86198b2869286b37642a587b381b370b34293613260324391a27176b082b072b032b0b280b1302130) = box11663_8_gram126_run96 :=
  run_from_eq row11663Orientation.signs 32 91 0x4293425343929342436132b064206198609853a790b6b2869286b37642a581b342938073406361326032a271436190414031752176b082b072b032b0a49093806430b1302130431060b8619890b680b6b2869286b376519487b381b370b364934093a1837083716321634063a092643261326032a07143614031432176b082b032b09380b130213091b860b8619890b680b6b2869286b37642a587b381b370b36493a293a18390837083716321639382643261326032436176b082b032b0b130213064b996b8a3b893b892b860b86198b2869286b37642a587b381b370b34293613260324391a27176b082b072b032b0b280b1302130 box11663_8_gram126_run0_eq (run_from_eq row11663Orientation.signs 32 59 0x4293425343929342436132b064206198609853a790b6b2869286b37642a581b342938073406361326032a271436190414031752176b082b072b032b0a49093806430b1302130431060b8619890b680b6b2869286b376519487b381b370b364934093a1837083716321634063a092643261326032a07143614031432176b082b032b09380b130213091b860b8619890b680b6b2869286b37642a587b381b370b36493a293a18390837083716321639382643261326032 box11663_8_gram126_run32_eq (run_from_eq row11663Orientation.signs 32 27 0x4293425343929342436132b064206198609853a790b6b2869286b37642a581b342938073406361326032a271436190414031752176b082b072b032b0a49093806430b1302130431060b8619890b680b6b2869286b376519487b381b370b364934093a1837083716321634063a092643261326032a071 box11663_8_gram126_run64_eq (box11663_8_gram126_run96_eq)))

def box11663_8_gram126 : Tree 12 := .close 123 0x4293425343929342436132b064206198609853a790b6b2869286b37642a581b342938073406361326032a271436190414031752176b082b072b032b0a49093806430b1302130431060b8619890b680b6b2869286b376519487b381b370b364934093a1837083716321634063a092643261326032a07143614031432176b082b032b09380b130213091b860b8619890b680b6b2869286b37642a587b381b370b36493a293a18390837083716321639382643261326032436176b082b032b0b130213064b996b8a3b893b892b860b86198b2869286b37642a587b381b370b34293613260324391a27176b082b072b032b0b280b1302130
private theorem box11663_8_gram126_checked : box11663_8_gram126.checkToFrom row11663Orientation.signs (fun _ => false) box11663_8_gram124_right = true :=
  Tree.checkToFrom_close_eq box11663_8_gram126_run (by decide +kernel)

def box11663_8_gram124 : Tree 12 := .split 111 0x91b86098b376a18370838073716321636132603276b032b061702130619887b381b370b3609892b6b286b376708380739132603276b082b032b0b830b1302130a3b892b8609892b690b6b286b37687b370b370838073603276b082b032b0b8306098b286b37687b370b370838073603276b082b032b0b286b37687b370b3603276b082b032b0b8306098b286b37670838073603276b082b032b0b28687b370b3603282b032b0b286b37676b082b0b260b830609890b67083a07380736032326096b8a3b860b8609890b687b370b36032b3803260b83096b882b6b083b863 8 11 (-84898407940891) box11663_8_gram125 box11663_8_gram126
private theorem box11663_8_gram124_checked : box11663_8_gram124.checkToFrom row11663Orientation.signs (fun _ => false) box11663_8_gram123_left = true :=
  Tree.checkToFrom_split_eq box11663_8_gram124_run box11663_8_gram124_left_eq box11663_8_gram124_right_eq box11663_8_gram125_checked box11663_8_gram126_checked

private def box11663_8_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_8_gram123_right.bind (run row11663Orientation.signs 4 0x86b996b8b89696b8))).map Grid.toRows)
private def box11663_8_gram127_run0 : Option (Grid 12) := box11663_8_gram127_run0Rows.map Grid.ofRows
private theorem box11663_8_gram127_run0_eq : (box11663_8_gram123_right.bind (run row11663Orientation.signs 4 0x86b996b8b89696b8)) = box11663_8_gram127_run0 := by decide +kernel

private theorem box11663_8_gram127_run : box11663_8_gram123_right.bind (run row11663Orientation.signs 4 0x86b996b8b89696b8) = box11663_8_gram127_run0 :=
  box11663_8_gram127_run0_eq

def box11663_8_gram127 : Tree 12 := .close 4 0x86b996b8b89696b8
private theorem box11663_8_gram127_checked : box11663_8_gram127.checkToFrom row11663Orientation.signs (fun _ => false) box11663_8_gram123_right = true :=
  Tree.checkToFrom_close_eq box11663_8_gram127_run (by decide +kernel)

def box11663_8_gram123 : Tree 12 := .split 0 0x0 8 11 (-66830534750215) box11663_8_gram124 box11663_8_gram127
private theorem box11663_8_gram123_checked : box11663_8_gram123.checkToFrom row11663Orientation.signs (fun _ => false) box11663_8_gram122_left = true :=
  Tree.checkToFrom_split_eq box11663_8_gram123_run box11663_8_gram123_left_eq box11663_8_gram123_right_eq box11663_8_gram124_checked box11663_8_gram127_checked

private theorem box11663_8_gram128_run : box11663_8_gram122_right.bind (run row11663Orientation.signs 0 0x0) = box11663_8_gram122_right :=
  run_from_zero row11663Orientation.signs 0 box11663_8_gram122_right

private def box11663_8_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_8_gram122_right 0 0 3 11 (160892363325204) false).map Grid.toRows)
private def box11663_8_gram128_left : Option (Grid 12) := box11663_8_gram128_leftRows.map Grid.ofRows
private theorem box11663_8_gram128_left_eq : splitChild? row11663Orientation.signs box11663_8_gram122_right 0 0 3 11 (160892363325204) false = box11663_8_gram128_left := by decide +kernel

private def box11663_8_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_8_gram122_right 0 0 3 11 (160892363325204) true).map Grid.toRows)
private def box11663_8_gram128_right : Option (Grid 12) := box11663_8_gram128_rightRows.map Grid.ofRows
private theorem box11663_8_gram128_right_eq : splitChild? row11663Orientation.signs box11663_8_gram122_right 0 0 3 11 (160892363325204) true = box11663_8_gram128_right := by decide +kernel

private theorem box11663_8_gram129_run : box11663_8_gram128_left.bind (run row11663Orientation.signs 0 0x0) = box11663_8_gram128_left :=
  run_from_zero row11663Orientation.signs 0 box11663_8_gram128_left

private def box11663_8_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_8_gram128_left 0 0 8 11 (-65498958314856) false).map Grid.toRows)
private def box11663_8_gram129_left : Option (Grid 12) := box11663_8_gram129_leftRows.map Grid.ofRows
private theorem box11663_8_gram129_left_eq : splitChild? row11663Orientation.signs box11663_8_gram128_left 0 0 8 11 (-65498958314856) false = box11663_8_gram129_left := by decide +kernel

private def box11663_8_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_8_gram128_left 0 0 8 11 (-65498958314856) true).map Grid.toRows)
private def box11663_8_gram129_right : Option (Grid 12) := box11663_8_gram129_rightRows.map Grid.ofRows
private theorem box11663_8_gram129_right_eq : splitChild? row11663Orientation.signs box11663_8_gram128_left 0 0 8 11 (-65498958314856) true = box11663_8_gram129_right := by decide +kernel

private def box11663_8_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_8_gram129_left.bind (run row11663Orientation.signs 1 0xa3b8))).map Grid.toRows)
private def box11663_8_gram130_run0 : Option (Grid 12) := box11663_8_gram130_run0Rows.map Grid.ofRows
private theorem box11663_8_gram130_run0_eq : (box11663_8_gram129_left.bind (run row11663Orientation.signs 1 0xa3b8)) = box11663_8_gram130_run0 := by decide +kernel

private theorem box11663_8_gram130_run : box11663_8_gram129_left.bind (run row11663Orientation.signs 1 0xa3b8) = box11663_8_gram130_run0 :=
  box11663_8_gram130_run0_eq

private def box11663_8_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_8_gram130_run0 0 0 0 11 (170618141446817) false).map Grid.toRows)
private def box11663_8_gram130_left : Option (Grid 12) := box11663_8_gram130_leftRows.map Grid.ofRows
private theorem box11663_8_gram130_left_eq : splitChild? row11663Orientation.signs box11663_8_gram130_run0 0 0 0 11 (170618141446817) false = box11663_8_gram130_left := by decide +kernel

private def box11663_8_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_8_gram130_run0 0 0 0 11 (170618141446817) true).map Grid.toRows)
private def box11663_8_gram130_right : Option (Grid 12) := box11663_8_gram130_rightRows.map Grid.ofRows
private theorem box11663_8_gram130_right_eq : splitChild? row11663Orientation.signs box11663_8_gram130_run0 0 0 0 11 (170618141446817) true = box11663_8_gram130_right := by decide +kernel

private def box11663_8_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_8_gram130_left.bind (run row11663Orientation.signs 3 0xa18381b3b130))).map Grid.toRows)
private def box11663_8_gram131_run0 : Option (Grid 12) := box11663_8_gram131_run0Rows.map Grid.ofRows
private theorem box11663_8_gram131_run0_eq : (box11663_8_gram130_left.bind (run row11663Orientation.signs 3 0xa18381b3b130)) = box11663_8_gram131_run0 := by decide +kernel

private theorem box11663_8_gram131_run : box11663_8_gram130_left.bind (run row11663Orientation.signs 3 0xa18381b3b130) = box11663_8_gram131_run0 :=
  box11663_8_gram131_run0_eq

private def box11663_8_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_8_gram131_run0 0 0 3 11 (137782141837352) false).map Grid.toRows)
private def box11663_8_gram131_left : Option (Grid 12) := box11663_8_gram131_leftRows.map Grid.ofRows
private theorem box11663_8_gram131_left_eq : splitChild? row11663Orientation.signs box11663_8_gram131_run0 0 0 3 11 (137782141837352) false = box11663_8_gram131_left := by decide +kernel

private def box11663_8_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_8_gram131_run0 0 0 3 11 (137782141837352) true).map Grid.toRows)
private def box11663_8_gram131_right : Option (Grid 12) := box11663_8_gram131_rightRows.map Grid.ofRows
private theorem box11663_8_gram131_right_eq : splitChild? row11663Orientation.signs box11663_8_gram131_run0 0 0 3 11 (137782141837352) true = box11663_8_gram131_right := by decide +kernel

private def box11663_8_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_8_gram131_left.bind (run row11663Orientation.signs 10 0x75a9619891ba96b876b381b360b3ba73b863b130))).map Grid.toRows)
private def box11663_8_gram132_run0 : Option (Grid 12) := box11663_8_gram132_run0Rows.map Grid.ofRows
private theorem box11663_8_gram132_run0_eq : (box11663_8_gram131_left.bind (run row11663Orientation.signs 10 0x75a9619891ba96b876b381b360b3ba73b863b130)) = box11663_8_gram132_run0 := by decide +kernel

private theorem box11663_8_gram132_run : box11663_8_gram131_left.bind (run row11663Orientation.signs 10 0x75a9619891ba96b876b381b360b3ba73b863b130) = box11663_8_gram132_run0 :=
  box11663_8_gram132_run0_eq

private def box11663_8_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_8_gram132_run0 0 0 8 11 (-86013832651894) false).map Grid.toRows)
private def box11663_8_gram132_left : Option (Grid 12) := box11663_8_gram132_leftRows.map Grid.ofRows
private theorem box11663_8_gram132_left_eq : splitChild? row11663Orientation.signs box11663_8_gram132_run0 0 0 8 11 (-86013832651894) false = box11663_8_gram132_left := by decide +kernel

private def box11663_8_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_8_gram132_run0 0 0 8 11 (-86013832651894) true).map Grid.toRows)
private def box11663_8_gram132_right : Option (Grid 12) := box11663_8_gram132_rightRows.map Grid.ofRows
private theorem box11663_8_gram132_right_eq : splitChild? row11663Orientation.signs box11663_8_gram132_run0 0 0 8 11 (-86013832651894) true = box11663_8_gram132_right := by decide +kernel

private def box11663_8_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_8_gram132_left.bind (run row11663Orientation.signs 32 0x71a55194a1839563716375828562653282b072b032b0b280b260b230613053ba91ba51bab5a9a9b896b8a3b893b8a1b861b860b8b3a853a782b687b381b370b3ba83b183b083))).map Grid.toRows)
private def box11663_8_gram133_run0 : Option (Grid 12) := box11663_8_gram133_run0Rows.map Grid.ofRows
private theorem box11663_8_gram133_run0_eq : (box11663_8_gram132_left.bind (run row11663Orientation.signs 32 0x71a55194a1839563716375828562653282b072b032b0b280b260b230613053ba91ba51bab5a9a9b896b8a3b893b8a1b861b860b8b3a853a782b687b381b370b3ba83b183b083)) = box11663_8_gram133_run0 := by decide +kernel

private def box11663_8_gram133_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_8_gram133_run0.bind (run row11663Orientation.signs 3 0x71a55194a183))).map Grid.toRows)
private def box11663_8_gram133_run32 : Option (Grid 12) := box11663_8_gram133_run32Rows.map Grid.ofRows
private theorem box11663_8_gram133_run32_eq : (box11663_8_gram133_run0.bind (run row11663Orientation.signs 3 0x71a55194a183)) = box11663_8_gram133_run32 := by decide +kernel

private theorem box11663_8_gram133_run : box11663_8_gram132_left.bind (run row11663Orientation.signs 35 0x71a55194a1839563716375828562653282b072b032b0b280b260b230613053ba91ba51bab5a9a9b896b8a3b893b8a1b861b860b8b3a853a782b687b381b370b3ba83b183b083) = box11663_8_gram133_run32 :=
  run_from_eq row11663Orientation.signs 32 3 0x71a55194a1839563716375828562653282b072b032b0b280b260b230613053ba91ba51bab5a9a9b896b8a3b893b8a1b861b860b8b3a853a782b687b381b370b3ba83b183b083 box11663_8_gram133_run0_eq (box11663_8_gram133_run32_eq)

def box11663_8_gram133 : Tree 12 := .close 35 0x71a55194a1839563716375828562653282b072b032b0b280b260b230613053ba91ba51bab5a9a9b896b8a3b893b8a1b861b860b8b3a853a782b687b381b370b3ba83b183b083
private theorem box11663_8_gram133_checked : box11663_8_gram133.checkToFrom row11663Orientation.signs (fun _ => false) box11663_8_gram132_left = true :=
  Tree.checkToFrom_close_eq box11663_8_gram133_run (by decide +kernel)

private def box11663_8_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_8_gram132_right.bind (run row11663Orientation.signs 24 0x4391b26332b02130b263913232b061302130b263926332b0b26332b0b26332b074a992b6b26332b064b996b8a3b893b8))).map Grid.toRows)
private def box11663_8_gram134_run0 : Option (Grid 12) := box11663_8_gram134_run0Rows.map Grid.ofRows
private theorem box11663_8_gram134_run0_eq : (box11663_8_gram132_right.bind (run row11663Orientation.signs 24 0x4391b26332b02130b263913232b061302130b263926332b0b26332b0b26332b074a992b6b26332b064b996b8a3b893b8)) = box11663_8_gram134_run0 := by decide +kernel

private theorem box11663_8_gram134_run : box11663_8_gram132_right.bind (run row11663Orientation.signs 24 0x4391b26332b02130b263913232b061302130b263926332b0b26332b0b26332b074a992b6b26332b064b996b8a3b893b8) = box11663_8_gram134_run0 :=
  box11663_8_gram134_run0_eq

private def box11663_8_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_8_gram134_run0 0 0 0 11 (152370809019771) false).map Grid.toRows)
private def box11663_8_gram134_left : Option (Grid 12) := box11663_8_gram134_leftRows.map Grid.ofRows
private theorem box11663_8_gram134_left_eq : splitChild? row11663Orientation.signs box11663_8_gram134_run0 0 0 0 11 (152370809019771) false = box11663_8_gram134_left := by decide +kernel

private def box11663_8_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_8_gram134_run0 0 0 0 11 (152370809019771) true).map Grid.toRows)
private def box11663_8_gram134_right : Option (Grid 12) := box11663_8_gram134_rightRows.map Grid.ofRows
private theorem box11663_8_gram134_right_eq : splitChild? row11663Orientation.signs box11663_8_gram134_run0 0 0 0 11 (152370809019771) true = box11663_8_gram134_right := by decide +kernel

private def box11663_8_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_8_gram134_left.bind (run row11663Orientation.signs 32 0x40a5a054a48340635062a45250426532643260324031431084b964b953a742a5a293b463426340634031752132b0a4909380b4302130431072b3649321634063a092a07143619041403193806430431092b690b680b6b28664937163406364326132603276b140314321402182b072b032b0213090b860b8b28642a551946493a2934293a183a0739263716321636132436182b032b0213091b861b8b28681b370b3613282b032b0b130))).map Grid.toRows)
private def box11663_8_gram135_run0 : Option (Grid 12) := box11663_8_gram135_run0Rows.map Grid.ofRows
private theorem box11663_8_gram135_run0_eq : (box11663_8_gram134_left.bind (run row11663Orientation.signs 32 0x40a5a054a48340635062a45250426532643260324031431084b964b953a742a5a293b463426340634031752132b0a4909380b4302130431072b3649321634063a092a07143619041403193806430431092b690b680b6b28664937163406364326132603276b140314321402182b072b032b0213090b860b8b28642a551946493a2934293a183a0739263716321636132436182b032b0213091b861b8b28681b370b3613282b032b0b130)) = box11663_8_gram135_run0 := by decide +kernel

private def box11663_8_gram135_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_8_gram135_run0.bind (run row11663Orientation.signs 32 0x40a5a054a48340635062a45250426532643260324031431084b964b953a742a5a293b463426340634031752132b0a4909380b4302130431072b3649321634063a092a07143619041403193806430431092b690b680b6b28664937163406364326132603276b140314321))).map Grid.toRows)
private def box11663_8_gram135_run32 : Option (Grid 12) := box11663_8_gram135_run32Rows.map Grid.ofRows
private theorem box11663_8_gram135_run32_eq : (box11663_8_gram135_run0.bind (run row11663Orientation.signs 32 0x40a5a054a48340635062a45250426532643260324031431084b964b953a742a5a293b463426340634031752132b0a4909380b4302130431072b3649321634063a092a07143619041403193806430431092b690b680b6b28664937163406364326132603276b140314321)) = box11663_8_gram135_run32 := by decide +kernel

private def box11663_8_gram135_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_8_gram135_run32.bind (run row11663Orientation.signs 21 0x40a5a054a48340635062a45250426532643260324031431084b964b953a742a5a293b463426340634031))).map Grid.toRows)
private def box11663_8_gram135_run64 : Option (Grid 12) := box11663_8_gram135_run64Rows.map Grid.ofRows
private theorem box11663_8_gram135_run64_eq : (box11663_8_gram135_run32.bind (run row11663Orientation.signs 21 0x40a5a054a48340635062a45250426532643260324031431084b964b953a742a5a293b463426340634031)) = box11663_8_gram135_run64 := by decide +kernel

private theorem box11663_8_gram135_run : box11663_8_gram134_left.bind (run row11663Orientation.signs 85 0x40a5a054a48340635062a45250426532643260324031431084b964b953a742a5a293b463426340634031752132b0a4909380b4302130431072b3649321634063a092a07143619041403193806430431092b690b680b6b28664937163406364326132603276b140314321402182b072b032b0213090b860b8b28642a551946493a2934293a183a0739263716321636132436182b032b0213091b861b8b28681b370b3613282b032b0b130) = box11663_8_gram135_run64 :=
  run_from_eq row11663Orientation.signs 32 53 0x40a5a054a48340635062a45250426532643260324031431084b964b953a742a5a293b463426340634031752132b0a4909380b4302130431072b3649321634063a092a07143619041403193806430431092b690b680b6b28664937163406364326132603276b140314321402182b072b032b0213090b860b8b28642a551946493a2934293a183a0739263716321636132436182b032b0213091b861b8b28681b370b3613282b032b0b130 box11663_8_gram135_run0_eq (run_from_eq row11663Orientation.signs 32 21 0x40a5a054a48340635062a45250426532643260324031431084b964b953a742a5a293b463426340634031752132b0a4909380b4302130431072b3649321634063a092a07143619041403193806430431092b690b680b6b28664937163406364326132603276b140314321 box11663_8_gram135_run32_eq (box11663_8_gram135_run64_eq))

def box11663_8_gram135 : Tree 12 := .close 85 0x40a5a054a48340635062a45250426532643260324031431084b964b953a742a5a293b463426340634031752132b0a4909380b4302130431072b3649321634063a092a07143619041403193806430431092b690b680b6b28664937163406364326132603276b140314321402182b072b032b0213090b860b8b28642a551946493a2934293a183a0739263716321636132436182b032b0213091b861b8b28681b370b3613282b032b0b130
private theorem box11663_8_gram135_checked : box11663_8_gram135.checkToFrom row11663Orientation.signs (fun _ => false) box11663_8_gram134_left = true :=
  Tree.checkToFrom_close_eq box11663_8_gram135_run (by decide +kernel)

private def box11663_8_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_8_gram134_right.bind (run row11663Orientation.signs 32 0x703171a57564516470b364937463645353929532653243615341752132b06430b23061b853a751a792b6b286b3765194649372637163913281326132603276b18231403175214321402132b0213061b892b642a55194a2934293a183b26372637163216391328132613276b1436132b06130213061b860b8619892b682b680b681b3b26371636132603232b0b230b130))).map Grid.toRows)
private def box11663_8_gram136_run0 : Option (Grid 12) := box11663_8_gram136_run0Rows.map Grid.ofRows
private theorem box11663_8_gram136_run0_eq : (box11663_8_gram134_right.bind (run row11663Orientation.signs 32 0x703171a57564516470b364937463645353929532653243615341752132b06430b23061b853a751a792b6b286b3765194649372637163913281326132603276b18231403175214321402132b0213061b892b642a55194a2934293a183b26372637163216391328132613276b1436132b06130213061b860b8619892b682b680b681b3b26371636132603232b0b230b130)) = box11663_8_gram136_run0 := by decide +kernel

private def box11663_8_gram136_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_8_gram136_run0.bind (run row11663Orientation.signs 32 0x703171a57564516470b364937463645353929532653243615341752132b06430b23061b853a751a792b6b286b3765194649372637163913281326132603276b18231403175214321402132b0213061b8))).map Grid.toRows)
private def box11663_8_gram136_run32 : Option (Grid 12) := box11663_8_gram136_run32Rows.map Grid.ofRows
private theorem box11663_8_gram136_run32_eq : (box11663_8_gram136_run0.bind (run row11663Orientation.signs 32 0x703171a57564516470b364937463645353929532653243615341752132b06430b23061b853a751a792b6b286b3765194649372637163913281326132603276b18231403175214321402132b0213061b8)) = box11663_8_gram136_run32 := by decide +kernel

private def box11663_8_gram136_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_8_gram136_run32.bind (run row11663Orientation.signs 8 0x703171a57564516470b3649374636453))).map Grid.toRows)
private def box11663_8_gram136_run64 : Option (Grid 12) := box11663_8_gram136_run64Rows.map Grid.ofRows
private theorem box11663_8_gram136_run64_eq : (box11663_8_gram136_run32.bind (run row11663Orientation.signs 8 0x703171a57564516470b3649374636453)) = box11663_8_gram136_run64 := by decide +kernel

private theorem box11663_8_gram136_run : box11663_8_gram134_right.bind (run row11663Orientation.signs 72 0x703171a57564516470b364937463645353929532653243615341752132b06430b23061b853a751a792b6b286b3765194649372637163913281326132603276b18231403175214321402132b0213061b892b642a55194a2934293a183b26372637163216391328132613276b1436132b06130213061b860b8619892b682b680b681b3b26371636132603232b0b230b130) = box11663_8_gram136_run64 :=
  run_from_eq row11663Orientation.signs 32 40 0x703171a57564516470b364937463645353929532653243615341752132b06430b23061b853a751a792b6b286b3765194649372637163913281326132603276b18231403175214321402132b0213061b892b642a55194a2934293a183b26372637163216391328132613276b1436132b06130213061b860b8619892b682b680b681b3b26371636132603232b0b230b130 box11663_8_gram136_run0_eq (run_from_eq row11663Orientation.signs 32 8 0x703171a57564516470b364937463645353929532653243615341752132b06430b23061b853a751a792b6b286b3765194649372637163913281326132603276b18231403175214321402132b0213061b8 box11663_8_gram136_run32_eq (box11663_8_gram136_run64_eq))

def box11663_8_gram136 : Tree 12 := .close 72 0x703171a57564516470b364937463645353929532653243615341752132b06430b23061b853a751a792b6b286b3765194649372637163913281326132603276b18231403175214321402132b0213061b892b642a55194a2934293a183b26372637163216391328132613276b1436132b06130213061b860b8619892b682b680b681b3b26371636132603232b0b230b130
private theorem box11663_8_gram136_checked : box11663_8_gram136.checkToFrom row11663Orientation.signs (fun _ => false) box11663_8_gram134_right = true :=
  Tree.checkToFrom_close_eq box11663_8_gram136_run (by decide +kernel)

def box11663_8_gram134 : Tree 12 := .split 24 0x4391b26332b02130b263913232b061302130b263926332b0b26332b0b26332b074a992b6b26332b064b996b8a3b893b8 0 11 (152370809019771) box11663_8_gram135 box11663_8_gram136
private theorem box11663_8_gram134_checked : box11663_8_gram134.checkToFrom row11663Orientation.signs (fun _ => false) box11663_8_gram132_right = true :=
  Tree.checkToFrom_split_eq box11663_8_gram134_run box11663_8_gram134_left_eq box11663_8_gram134_right_eq box11663_8_gram135_checked box11663_8_gram136_checked

def box11663_8_gram132 : Tree 12 := .split 10 0x75a9619891ba96b876b381b360b3ba73b863b130 8 11 (-86013832651894) box11663_8_gram133 box11663_8_gram134
private theorem box11663_8_gram132_checked : box11663_8_gram132.checkToFrom row11663Orientation.signs (fun _ => false) box11663_8_gram131_left = true :=
  Tree.checkToFrom_split_eq box11663_8_gram132_run box11663_8_gram132_left_eq box11663_8_gram132_right_eq box11663_8_gram133_checked box11663_8_gram134_checked

private def box11663_8_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_8_gram131_right.bind (run row11663Orientation.signs 1 0xb083))).map Grid.toRows)
private def box11663_8_gram137_run0 : Option (Grid 12) := box11663_8_gram137_run0Rows.map Grid.ofRows
private theorem box11663_8_gram137_run0_eq : (box11663_8_gram131_right.bind (run row11663Orientation.signs 1 0xb083)) = box11663_8_gram137_run0 := by decide +kernel

private theorem box11663_8_gram137_run : box11663_8_gram131_right.bind (run row11663Orientation.signs 1 0xb083) = box11663_8_gram137_run0 :=
  box11663_8_gram137_run0_eq

def box11663_8_gram137 : Tree 12 := .close 1 0xb083
private theorem box11663_8_gram137_checked : box11663_8_gram137.checkToFrom row11663Orientation.signs (fun _ => false) box11663_8_gram131_right = true :=
  Tree.checkToFrom_close_eq box11663_8_gram137_run (by decide +kernel)

def box11663_8_gram131 : Tree 12 := .split 3 0xa18381b3b130 3 11 (137782141837352) box11663_8_gram132 box11663_8_gram137
private theorem box11663_8_gram131_checked : box11663_8_gram131.checkToFrom row11663Orientation.signs (fun _ => false) box11663_8_gram130_left = true :=
  Tree.checkToFrom_split_eq box11663_8_gram131_run box11663_8_gram131_left_eq box11663_8_gram131_right_eq box11663_8_gram132_checked box11663_8_gram137_checked

private theorem box11663_8_gram138_run : box11663_8_gram130_right.bind (run row11663Orientation.signs 0 0x0) = box11663_8_gram130_right :=
  run_from_zero row11663Orientation.signs 0 box11663_8_gram130_right

private def box11663_8_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_8_gram130_right 0 0 3 11 (137782141837352) false).map Grid.toRows)
private def box11663_8_gram138_left : Option (Grid 12) := box11663_8_gram138_leftRows.map Grid.ofRows
private theorem box11663_8_gram138_left_eq : splitChild? row11663Orientation.signs box11663_8_gram130_right 0 0 3 11 (137782141837352) false = box11663_8_gram138_left := by decide +kernel

private def box11663_8_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_8_gram130_right 0 0 3 11 (137782141837352) true).map Grid.toRows)
private def box11663_8_gram138_right : Option (Grid 12) := box11663_8_gram138_rightRows.map Grid.ofRows
private theorem box11663_8_gram138_right_eq : splitChild? row11663Orientation.signs box11663_8_gram130_right 0 0 3 11 (137782141837352) true = box11663_8_gram138_right := by decide +kernel

private def box11663_8_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_8_gram138_left.bind (run row11663Orientation.signs 19 0x31828132823121303210218321303210218332b0213082b681b3b263b063603232b0b230b130))).map Grid.toRows)
private def box11663_8_gram139_run0 : Option (Grid 12) := box11663_8_gram139_run0Rows.map Grid.ofRows
private theorem box11663_8_gram139_run0_eq : (box11663_8_gram138_left.bind (run row11663Orientation.signs 19 0x31828132823121303210218321303210218332b0213082b681b3b263b063603232b0b230b130)) = box11663_8_gram139_run0 := by decide +kernel

private theorem box11663_8_gram139_run : box11663_8_gram138_left.bind (run row11663Orientation.signs 19 0x31828132823121303210218321303210218332b0213082b681b3b263b063603232b0b230b130) = box11663_8_gram139_run0 :=
  box11663_8_gram139_run0_eq

def box11663_8_gram139 : Tree 12 := .close 19 0x31828132823121303210218321303210218332b0213082b681b3b263b063603232b0b230b130
private theorem box11663_8_gram139_checked : box11663_8_gram139.checkToFrom row11663Orientation.signs (fun _ => false) box11663_8_gram138_left = true :=
  Tree.checkToFrom_close_eq box11663_8_gram139_run (by decide +kernel)

private def box11663_8_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_8_gram138_right.bind (run row11663Orientation.signs 1 0xb083))).map Grid.toRows)
private def box11663_8_gram140_run0 : Option (Grid 12) := box11663_8_gram140_run0Rows.map Grid.ofRows
private theorem box11663_8_gram140_run0_eq : (box11663_8_gram138_right.bind (run row11663Orientation.signs 1 0xb083)) = box11663_8_gram140_run0 := by decide +kernel

private theorem box11663_8_gram140_run : box11663_8_gram138_right.bind (run row11663Orientation.signs 1 0xb083) = box11663_8_gram140_run0 :=
  box11663_8_gram140_run0_eq

def box11663_8_gram140 : Tree 12 := .close 1 0xb083
private theorem box11663_8_gram140_checked : box11663_8_gram140.checkToFrom row11663Orientation.signs (fun _ => false) box11663_8_gram138_right = true :=
  Tree.checkToFrom_close_eq box11663_8_gram140_run (by decide +kernel)

def box11663_8_gram138 : Tree 12 := .split 0 0x0 3 11 (137782141837352) box11663_8_gram139 box11663_8_gram140
private theorem box11663_8_gram138_checked : box11663_8_gram138.checkToFrom row11663Orientation.signs (fun _ => false) box11663_8_gram130_right = true :=
  Tree.checkToFrom_split_eq box11663_8_gram138_run box11663_8_gram138_left_eq box11663_8_gram138_right_eq box11663_8_gram139_checked box11663_8_gram140_checked

def box11663_8_gram130 : Tree 12 := .split 1 0xa3b8 0 11 (170618141446817) box11663_8_gram131 box11663_8_gram138
private theorem box11663_8_gram130_checked : box11663_8_gram130.checkToFrom row11663Orientation.signs (fun _ => false) box11663_8_gram129_left = true :=
  Tree.checkToFrom_split_eq box11663_8_gram130_run box11663_8_gram130_left_eq box11663_8_gram130_right_eq box11663_8_gram131_checked box11663_8_gram138_checked

private def box11663_8_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_8_gram129_right.bind (run row11663Orientation.signs 2 0x86b996b8))).map Grid.toRows)
private def box11663_8_gram141_run0 : Option (Grid 12) := box11663_8_gram141_run0Rows.map Grid.ofRows
private theorem box11663_8_gram141_run0_eq : (box11663_8_gram129_right.bind (run row11663Orientation.signs 2 0x86b996b8)) = box11663_8_gram141_run0 := by decide +kernel

private theorem box11663_8_gram141_run : box11663_8_gram129_right.bind (run row11663Orientation.signs 2 0x86b996b8) = box11663_8_gram141_run0 :=
  box11663_8_gram141_run0_eq

def box11663_8_gram141 : Tree 12 := .close 2 0x86b996b8
private theorem box11663_8_gram141_checked : box11663_8_gram141.checkToFrom row11663Orientation.signs (fun _ => false) box11663_8_gram129_right = true :=
  Tree.checkToFrom_close_eq box11663_8_gram141_run (by decide +kernel)

def box11663_8_gram129 : Tree 12 := .split 0 0x0 8 11 (-65498958314856) box11663_8_gram130 box11663_8_gram141
private theorem box11663_8_gram129_checked : box11663_8_gram129.checkToFrom row11663Orientation.signs (fun _ => false) box11663_8_gram128_left = true :=
  Tree.checkToFrom_split_eq box11663_8_gram129_run box11663_8_gram129_left_eq box11663_8_gram129_right_eq box11663_8_gram130_checked box11663_8_gram141_checked

private def box11663_8_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_8_gram128_right.bind (run row11663Orientation.signs 1 0x96b3))).map Grid.toRows)
private def box11663_8_gram142_run0 : Option (Grid 12) := box11663_8_gram142_run0Rows.map Grid.ofRows
private theorem box11663_8_gram142_run0_eq : (box11663_8_gram128_right.bind (run row11663Orientation.signs 1 0x96b3)) = box11663_8_gram142_run0 := by decide +kernel

private theorem box11663_8_gram142_run : box11663_8_gram128_right.bind (run row11663Orientation.signs 1 0x96b3) = box11663_8_gram142_run0 :=
  box11663_8_gram142_run0_eq

def box11663_8_gram142 : Tree 12 := .close 1 0x96b3
private theorem box11663_8_gram142_checked : box11663_8_gram142.checkToFrom row11663Orientation.signs (fun _ => false) box11663_8_gram128_right = true :=
  Tree.checkToFrom_close_eq box11663_8_gram142_run (by decide +kernel)

def box11663_8_gram128 : Tree 12 := .split 0 0x0 3 11 (160892363325204) box11663_8_gram129 box11663_8_gram142
private theorem box11663_8_gram128_checked : box11663_8_gram128.checkToFrom row11663Orientation.signs (fun _ => false) box11663_8_gram122_right = true :=
  Tree.checkToFrom_split_eq box11663_8_gram128_run box11663_8_gram128_left_eq box11663_8_gram128_right_eq box11663_8_gram129_checked box11663_8_gram142_checked

def box11663_8_gram122 : Tree 12 := .split 6 0x908393b67263a3b763b7b263 0 11 (134123476592726) box11663_8_gram123 box11663_8_gram128
theorem box11663_8_gram122_checked : box11663_8_gram122.checkToFrom row11663Orientation.signs (fun _ => false) box11663_8_gram30_right = true :=
  Tree.checkToFrom_split_eq box11663_8_gram122_run box11663_8_gram122_left_eq box11663_8_gram122_right_eq box11663_8_gram123_checked box11663_8_gram128_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
