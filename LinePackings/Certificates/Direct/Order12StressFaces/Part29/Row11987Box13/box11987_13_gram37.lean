module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row11987Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row11987Box13.Bounds

/-! # Gram checks for row 11987 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11987_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_13_gram1_right.bind (run row11987Orientation.signs 8 0x54808470b0754071b085a085b8758750))).map Grid.toRows)
private def box11987_13_gram37_run0 : Option (Grid 12) := box11987_13_gram37_run0Rows.map Grid.ofRows
private theorem box11987_13_gram37_run0_eq : (box11987_13_gram1_right.bind (run row11987Orientation.signs 8 0x54808470b0754071b085a085b8758750)) = box11987_13_gram37_run0 := by decide +kernel

private theorem box11987_13_gram37_run : box11987_13_gram1_right.bind (run row11987Orientation.signs 8 0x54808470b0754071b085a085b8758750) = box11987_13_gram37_run0 :=
  box11987_13_gram37_run0_eq

private def box11987_13_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_13_gram37_run0 0 0 0 7 (69729529933525) false).map Grid.toRows)
private def box11987_13_gram37_left : Option (Grid 12) := box11987_13_gram37_leftRows.map Grid.ofRows
private theorem box11987_13_gram37_left_eq : splitChild? row11987Orientation.signs box11987_13_gram37_run0 0 0 0 7 (69729529933525) false = box11987_13_gram37_left := by decide +kernel

private def box11987_13_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_13_gram37_run0 0 0 0 7 (69729529933525) true).map Grid.toRows)
private def box11987_13_gram37_right : Option (Grid 12) := box11987_13_gram37_rightRows.map Grid.ofRows
private theorem box11987_13_gram37_right_eq : splitChild? row11987Orientation.signs box11987_13_gram37_run0 0 0 0 7 (69729529933525) true = box11987_13_gram37_right := by decide +kernel

private def box11987_13_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_13_gram37_left.bind (run row11987Orientation.signs 2 0x42102170))).map Grid.toRows)
private def box11987_13_gram38_run0 : Option (Grid 12) := box11987_13_gram38_run0Rows.map Grid.ofRows
private theorem box11987_13_gram38_run0_eq : (box11987_13_gram37_left.bind (run row11987Orientation.signs 2 0x42102170)) = box11987_13_gram38_run0 := by decide +kernel

private theorem box11987_13_gram38_run : box11987_13_gram37_left.bind (run row11987Orientation.signs 2 0x42102170) = box11987_13_gram38_run0 :=
  box11987_13_gram38_run0_eq

private def box11987_13_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_13_gram38_run0 0 0 0 5 (142736931864247) false).map Grid.toRows)
private def box11987_13_gram38_left : Option (Grid 12) := box11987_13_gram38_leftRows.map Grid.ofRows
private theorem box11987_13_gram38_left_eq : splitChild? row11987Orientation.signs box11987_13_gram38_run0 0 0 0 5 (142736931864247) false = box11987_13_gram38_left := by decide +kernel

private def box11987_13_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_13_gram38_run0 0 0 0 5 (142736931864247) true).map Grid.toRows)
private def box11987_13_gram38_right : Option (Grid 12) := box11987_13_gram38_rightRows.map Grid.ofRows
private theorem box11987_13_gram38_right_eq : splitChild? row11987Orientation.signs box11987_13_gram38_run0 0 0 0 5 (142736931864247) true = box11987_13_gram38_right := by decide +kernel

private theorem box11987_13_gram39_run : box11987_13_gram38_left.bind (run row11987Orientation.signs 0 0x0) = box11987_13_gram38_left :=
  run_from_zero row11987Orientation.signs 0 box11987_13_gram38_left

private def box11987_13_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_13_gram38_left 0 0 0 7 (50706646037796) false).map Grid.toRows)
private def box11987_13_gram39_left : Option (Grid 12) := box11987_13_gram39_leftRows.map Grid.ofRows
private theorem box11987_13_gram39_left_eq : splitChild? row11987Orientation.signs box11987_13_gram38_left 0 0 0 7 (50706646037796) false = box11987_13_gram39_left := by decide +kernel

private def box11987_13_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_13_gram38_left 0 0 0 7 (50706646037796) true).map Grid.toRows)
private def box11987_13_gram39_right : Option (Grid 12) := box11987_13_gram39_rightRows.map Grid.ofRows
private theorem box11987_13_gram39_right_eq : splitChild? row11987Orientation.signs box11987_13_gram38_left 0 0 0 7 (50706646037796) true = box11987_13_gram39_right := by decide +kernel

private def box11987_13_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_13_gram39_left.bind (run row11987Orientation.signs 12 0x54bab470b075b073b375427053a8a8754071537087307130))).map Grid.toRows)
private def box11987_13_gram40_run0 : Option (Grid 12) := box11987_13_gram40_run0Rows.map Grid.ofRows
private theorem box11987_13_gram40_run0_eq : (box11987_13_gram39_left.bind (run row11987Orientation.signs 12 0x54bab470b075b073b375427053a8a8754071537087307130)) = box11987_13_gram40_run0 := by decide +kernel

private theorem box11987_13_gram40_run : box11987_13_gram39_left.bind (run row11987Orientation.signs 12 0x54bab470b075b073b375427053a8a8754071537087307130) = box11987_13_gram40_run0 :=
  box11987_13_gram40_run0_eq

private def box11987_13_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_13_gram40_run0 0 0 0 5 (128272439686647) false).map Grid.toRows)
private def box11987_13_gram40_left : Option (Grid 12) := box11987_13_gram40_leftRows.map Grid.ofRows
private theorem box11987_13_gram40_left_eq : splitChild? row11987Orientation.signs box11987_13_gram40_run0 0 0 0 5 (128272439686647) false = box11987_13_gram40_left := by decide +kernel

private def box11987_13_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_13_gram40_run0 0 0 0 5 (128272439686647) true).map Grid.toRows)
private def box11987_13_gram40_right : Option (Grid 12) := box11987_13_gram40_rightRows.map Grid.ofRows
private theorem box11987_13_gram40_right_eq : splitChild? row11987Orientation.signs box11987_13_gram40_run0 0 0 0 5 (128272439686647) true = box11987_13_gram40_right := by decide +kernel

private def box11987_13_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_13_gram40_left.bind (run row11987Orientation.signs 7 0x4031437043104075705454707450))).map Grid.toRows)
private def box11987_13_gram41_run0 : Option (Grid 12) := box11987_13_gram41_run0Rows.map Grid.ofRows
private theorem box11987_13_gram41_run0_eq : (box11987_13_gram40_left.bind (run row11987Orientation.signs 7 0x4031437043104075705454707450)) = box11987_13_gram41_run0 := by decide +kernel

private theorem box11987_13_gram41_run : box11987_13_gram40_left.bind (run row11987Orientation.signs 7 0x4031437043104075705454707450) = box11987_13_gram41_run0 :=
  box11987_13_gram41_run0_eq

def box11987_13_gram41 : Tree 12 := .close 7 0x4031437043104075705454707450
private theorem box11987_13_gram41_checked : box11987_13_gram41.checkToFrom row11987Orientation.signs (fun _ => false) box11987_13_gram40_left = true :=
  Tree.checkToFrom_close_eq box11987_13_gram41_run (by decide +kernel)

private def box11987_13_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_13_gram40_right.bind (run row11987Orientation.signs 32 0x764074ba60b8649880b58694b05460b24071b25186b076b0b480847064705470b17021708450873074ba51b8b27681b580b57285b085b87551748254b154b0547183807360b260724071b25176b04270b17081702170b450825087308130513074ba54ba53a8b27680b57285b085a875b1a451748254b054a1837183807376b0548084708170b450825087308130a3b780b5b085a875b375b05480736052875053405120))).map Grid.toRows)
private def box11987_13_gram42_run0 : Option (Grid 12) := box11987_13_gram42_run0Rows.map Grid.ofRows
private theorem box11987_13_gram42_run0_eq : (box11987_13_gram40_right.bind (run row11987Orientation.signs 32 0x764074ba60b8649880b58694b05460b24071b25186b076b0b480847064705470b17021708450873074ba51b8b27681b580b57285b085b87551748254b154b0547183807360b260724071b25176b04270b17081702170b450825087308130513074ba54ba53a8b27680b57285b085a875b1a451748254b054a1837183807376b0548084708170b450825087308130a3b780b5b085a875b375b05480736052875053405120)) = box11987_13_gram42_run0 := by decide +kernel

private def box11987_13_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_13_gram42_run0.bind (run row11987Orientation.signs 32 0x764074ba60b8649880b58694b05460b24071b25186b076b0b480847064705470b17021708450873074ba51b8b27681b580b57285b085b87551748254b154b0547183807360b260724071b25176b04270b17081702170b450825087308130513074ba54ba))).map Grid.toRows)
private def box11987_13_gram42_run32 : Option (Grid 12) := box11987_13_gram42_run32Rows.map Grid.ofRows
private theorem box11987_13_gram42_run32_eq : (box11987_13_gram42_run0.bind (run row11987Orientation.signs 32 0x764074ba60b8649880b58694b05460b24071b25186b076b0b480847064705470b17021708450873074ba51b8b27681b580b57285b085b87551748254b154b0547183807360b260724071b25176b04270b17081702170b450825087308130513074ba54ba)) = box11987_13_gram42_run32 := by decide +kernel

private def box11987_13_gram42_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_13_gram42_run32.bind (run row11987Orientation.signs 18 0x764074ba60b8649880b58694b05460b24071b25186b076b0b480847064705470b1702170))).map Grid.toRows)
private def box11987_13_gram42_run64 : Option (Grid 12) := box11987_13_gram42_run64Rows.map Grid.ofRows
private theorem box11987_13_gram42_run64_eq : (box11987_13_gram42_run32.bind (run row11987Orientation.signs 18 0x764074ba60b8649880b58694b05460b24071b25186b076b0b480847064705470b1702170)) = box11987_13_gram42_run64 := by decide +kernel

private theorem box11987_13_gram42_run : box11987_13_gram40_right.bind (run row11987Orientation.signs 82 0x764074ba60b8649880b58694b05460b24071b25186b076b0b480847064705470b17021708450873074ba51b8b27681b580b57285b085b87551748254b154b0547183807360b260724071b25176b04270b17081702170b450825087308130513074ba54ba53a8b27680b57285b085a875b1a451748254b054a1837183807376b0548084708170b450825087308130a3b780b5b085a875b375b05480736052875053405120) = box11987_13_gram42_run64 :=
  run_from_eq row11987Orientation.signs 32 50 0x764074ba60b8649880b58694b05460b24071b25186b076b0b480847064705470b17021708450873074ba51b8b27681b580b57285b085b87551748254b154b0547183807360b260724071b25176b04270b17081702170b450825087308130513074ba54ba53a8b27680b57285b085a875b1a451748254b054a1837183807376b0548084708170b450825087308130a3b780b5b085a875b375b05480736052875053405120 box11987_13_gram42_run0_eq (run_from_eq row11987Orientation.signs 32 18 0x764074ba60b8649880b58694b05460b24071b25186b076b0b480847064705470b17021708450873074ba51b8b27681b580b57285b085b87551748254b154b0547183807360b260724071b25176b04270b17081702170b450825087308130513074ba54ba box11987_13_gram42_run32_eq (box11987_13_gram42_run64_eq))

def box11987_13_gram42 : Tree 12 := .close 82 0x764074ba60b8649880b58694b05460b24071b25186b076b0b480847064705470b17021708450873074ba51b8b27681b580b57285b085b87551748254b154b0547183807360b260724071b25176b04270b17081702170b450825087308130513074ba54ba53a8b27680b57285b085a875b1a451748254b054a1837183807376b0548084708170b450825087308130a3b780b5b085a875b375b05480736052875053405120
private theorem box11987_13_gram42_checked : box11987_13_gram42.checkToFrom row11987Orientation.signs (fun _ => false) box11987_13_gram40_right = true :=
  Tree.checkToFrom_close_eq box11987_13_gram42_run (by decide +kernel)

def box11987_13_gram40 : Tree 12 := .split 12 0x54bab470b075b073b375427053a8a8754071537087307130 0 5 (128272439686647) box11987_13_gram41 box11987_13_gram42
private theorem box11987_13_gram40_checked : box11987_13_gram40.checkToFrom row11987Orientation.signs (fun _ => false) box11987_13_gram39_left = true :=
  Tree.checkToFrom_split_eq box11987_13_gram40_run box11987_13_gram40_left_eq box11987_13_gram40_right_eq box11987_13_gram41_checked box11987_13_gram42_checked

private def box11987_13_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_13_gram39_right.bind (run row11987Orientation.signs 16 0x90a4a983a3b7a0b780b5b375b054534054bab47053a8a8754071517087507130))).map Grid.toRows)
private def box11987_13_gram43_run0 : Option (Grid 12) := box11987_13_gram43_run0Rows.map Grid.ofRows
private theorem box11987_13_gram43_run0_eq : (box11987_13_gram39_right.bind (run row11987Orientation.signs 16 0x90a4a983a3b7a0b780b5b375b054534054bab47053a8a8754071517087507130)) = box11987_13_gram43_run0 := by decide +kernel

private theorem box11987_13_gram43_run : box11987_13_gram39_right.bind (run row11987Orientation.signs 16 0x90a4a983a3b7a0b780b5b375b054534054bab47053a8a8754071517087507130) = box11987_13_gram43_run0 :=
  box11987_13_gram43_run0_eq

private def box11987_13_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_13_gram43_run0 0 0 0 5 (128272439686647) false).map Grid.toRows)
private def box11987_13_gram43_left : Option (Grid 12) := box11987_13_gram43_leftRows.map Grid.ofRows
private theorem box11987_13_gram43_left_eq : splitChild? row11987Orientation.signs box11987_13_gram43_run0 0 0 0 5 (128272439686647) false = box11987_13_gram43_left := by decide +kernel

private def box11987_13_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_13_gram43_run0 0 0 0 5 (128272439686647) true).map Grid.toRows)
private def box11987_13_gram43_right : Option (Grid 12) := box11987_13_gram43_rightRows.map Grid.ofRows
private theorem box11987_13_gram43_right_eq : splitChild? row11987Orientation.signs box11987_13_gram43_run0 0 0 0 5 (128272439686647) true = box11987_13_gram43_right := by decide +kernel

private def box11987_13_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_13_gram43_left.bind (run row11987Orientation.signs 25 0xb27690a4a98051b881b5b1a490a4a18381b5a980b850b1a490a45174b054a1838170b4508450825054baa0b780b5b054b450))).map Grid.toRows)
private def box11987_13_gram44_run0 : Option (Grid 12) := box11987_13_gram44_run0Rows.map Grid.ofRows
private theorem box11987_13_gram44_run0_eq : (box11987_13_gram43_left.bind (run row11987Orientation.signs 25 0xb27690a4a98051b881b5b1a490a4a18381b5a980b850b1a490a45174b054a1838170b4508450825054baa0b780b5b054b450)) = box11987_13_gram44_run0 := by decide +kernel

private theorem box11987_13_gram44_run : box11987_13_gram43_left.bind (run row11987Orientation.signs 25 0xb27690a4a98051b881b5b1a490a4a18381b5a980b850b1a490a45174b054a1838170b4508450825054baa0b780b5b054b450) = box11987_13_gram44_run0 :=
  box11987_13_gram44_run0_eq

private def box11987_13_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_13_gram44_run0 0 0 0 7 (60218087985660) false).map Grid.toRows)
private def box11987_13_gram44_left : Option (Grid 12) := box11987_13_gram44_leftRows.map Grid.ofRows
private theorem box11987_13_gram44_left_eq : splitChild? row11987Orientation.signs box11987_13_gram44_run0 0 0 0 7 (60218087985660) false = box11987_13_gram44_left := by decide +kernel

private def box11987_13_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_13_gram44_run0 0 0 0 7 (60218087985660) true).map Grid.toRows)
private def box11987_13_gram44_right : Option (Grid 12) := box11987_13_gram44_rightRows.map Grid.ofRows
private theorem box11987_13_gram44_right_eq : splitChild? row11987Orientation.signs box11987_13_gram44_run0 0 0 0 7 (60218087985660) true = box11987_13_gram44_right := by decide +kernel

private def box11987_13_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_13_gram44_left.bind (run row11987Orientation.signs 32 0x706460b264724071b251425176b064705470b170517021707450b075517460745074b1547154b05476b260b24071b451b2515470b17051702170745072507130))).map Grid.toRows)
private def box11987_13_gram45_run0 : Option (Grid 12) := box11987_13_gram45_run0Rows.map Grid.ofRows
private theorem box11987_13_gram45_run0_eq : (box11987_13_gram44_left.bind (run row11987Orientation.signs 32 0x706460b264724071b251425176b064705470b170517021707450b075517460745074b1547154b05476b260b24071b451b2515470b17051702170745072507130)) = box11987_13_gram45_run0 := by decide +kernel

private theorem box11987_13_gram45_run : box11987_13_gram44_left.bind (run row11987Orientation.signs 32 0x706460b264724071b251425176b064705470b170517021707450b075517460745074b1547154b05476b260b24071b451b2515470b17051702170745072507130) = box11987_13_gram45_run0 :=
  box11987_13_gram45_run0_eq

def box11987_13_gram45 : Tree 12 := .close 32 0x706460b264724071b251425176b064705470b170517021707450b075517460745074b1547154b05476b260b24071b451b2515470b17051702170745072507130
private theorem box11987_13_gram45_checked : box11987_13_gram45.checkToFrom row11987Orientation.signs (fun _ => false) box11987_13_gram44_left = true :=
  Tree.checkToFrom_close_eq box11987_13_gram45_run (by decide +kernel)

private def box11987_13_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_13_gram44_right.bind (run row11987Orientation.signs 27 0x429892b6b985928582544271b25195808470b1702170845051b895a87285b875a8759084517482544271407184702170875072507130))).map Grid.toRows)
private def box11987_13_gram46_run0 : Option (Grid 12) := box11987_13_gram46_run0Rows.map Grid.ofRows
private theorem box11987_13_gram46_run0_eq : (box11987_13_gram44_right.bind (run row11987Orientation.signs 27 0x429892b6b985928582544271b25195808470b1702170845051b895a87285b875a8759084517482544271407184702170875072507130)) = box11987_13_gram46_run0 := by decide +kernel

private theorem box11987_13_gram46_run : box11987_13_gram44_right.bind (run row11987Orientation.signs 27 0x429892b6b985928582544271b25195808470b1702170845051b895a87285b875a8759084517482544271407184702170875072507130) = box11987_13_gram46_run0 :=
  box11987_13_gram46_run0_eq

def box11987_13_gram46 : Tree 12 := .close 27 0x429892b6b985928582544271b25195808470b1702170845051b895a87285b875a8759084517482544271407184702170875072507130
private theorem box11987_13_gram46_checked : box11987_13_gram46.checkToFrom row11987Orientation.signs (fun _ => false) box11987_13_gram44_right = true :=
  Tree.checkToFrom_close_eq box11987_13_gram46_run (by decide +kernel)

def box11987_13_gram44 : Tree 12 := .split 25 0xb27690a4a98051b881b5b1a490a4a18381b5a980b850b1a490a45174b054a1838170b4508450825054baa0b780b5b054b450 0 7 (60218087985660) box11987_13_gram45 box11987_13_gram46
private theorem box11987_13_gram44_checked : box11987_13_gram44.checkToFrom row11987Orientation.signs (fun _ => false) box11987_13_gram43_left = true :=
  Tree.checkToFrom_split_eq box11987_13_gram44_run box11987_13_gram44_left_eq box11987_13_gram44_right_eq box11987_13_gram45_checked box11987_13_gram46_checked

private def box11987_13_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_13_gram43_right.bind (run row11987Orientation.signs 27 0xb096b9859084607460b2407176b074a0958084708450b250713095a890a880b570a5b285b085a085b875b07590846052847087508450))).map Grid.toRows)
private def box11987_13_gram47_run0 : Option (Grid 12) := box11987_13_gram47_run0Rows.map Grid.ofRows
private theorem box11987_13_gram47_run0_eq : (box11987_13_gram43_right.bind (run row11987Orientation.signs 27 0xb096b9859084607460b2407176b074a0958084708450b250713095a890a880b570a5b285b085a085b875b07590846052847087508450)) = box11987_13_gram47_run0 := by decide +kernel

private theorem box11987_13_gram47_run : box11987_13_gram43_right.bind (run row11987Orientation.signs 27 0xb096b9859084607460b2407176b074a0958084708450b250713095a890a880b570a5b285b085a085b875b07590846052847087508450) = box11987_13_gram47_run0 :=
  box11987_13_gram47_run0_eq

def box11987_13_gram47 : Tree 12 := .close 27 0xb096b9859084607460b2407176b074a0958084708450b250713095a890a880b570a5b285b085a085b875b07590846052847087508450
private theorem box11987_13_gram47_checked : box11987_13_gram47.checkToFrom row11987Orientation.signs (fun _ => false) box11987_13_gram43_right = true :=
  Tree.checkToFrom_close_eq box11987_13_gram47_run (by decide +kernel)

def box11987_13_gram43 : Tree 12 := .split 16 0x90a4a983a3b7a0b780b5b375b054534054bab47053a8a8754071517087507130 0 5 (128272439686647) box11987_13_gram44 box11987_13_gram47
private theorem box11987_13_gram43_checked : box11987_13_gram43.checkToFrom row11987Orientation.signs (fun _ => false) box11987_13_gram39_right = true :=
  Tree.checkToFrom_split_eq box11987_13_gram43_run box11987_13_gram43_left_eq box11987_13_gram43_right_eq box11987_13_gram44_checked box11987_13_gram47_checked

def box11987_13_gram39 : Tree 12 := .split 0 0x0 0 7 (50706646037796) box11987_13_gram40 box11987_13_gram43
private theorem box11987_13_gram39_checked : box11987_13_gram39.checkToFrom row11987Orientation.signs (fun _ => false) box11987_13_gram38_left = true :=
  Tree.checkToFrom_split_eq box11987_13_gram39_run box11987_13_gram39_left_eq box11987_13_gram39_right_eq box11987_13_gram40_checked box11987_13_gram43_checked

private def box11987_13_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_13_gram38_right.bind (run row11987Orientation.signs 3 0x513053878750))).map Grid.toRows)
private def box11987_13_gram48_run0 : Option (Grid 12) := box11987_13_gram48_run0Rows.map Grid.ofRows
private theorem box11987_13_gram48_run0_eq : (box11987_13_gram38_right.bind (run row11987Orientation.signs 3 0x513053878750)) = box11987_13_gram48_run0 := by decide +kernel

private theorem box11987_13_gram48_run : box11987_13_gram38_right.bind (run row11987Orientation.signs 3 0x513053878750) = box11987_13_gram48_run0 :=
  box11987_13_gram48_run0_eq

def box11987_13_gram48 : Tree 12 := .close 3 0x513053878750
private theorem box11987_13_gram48_checked : box11987_13_gram48.checkToFrom row11987Orientation.signs (fun _ => false) box11987_13_gram38_right = true :=
  Tree.checkToFrom_close_eq box11987_13_gram48_run (by decide +kernel)

def box11987_13_gram38 : Tree 12 := .split 2 0x42102170 0 5 (142736931864247) box11987_13_gram39 box11987_13_gram48
private theorem box11987_13_gram38_checked : box11987_13_gram38.checkToFrom row11987Orientation.signs (fun _ => false) box11987_13_gram37_left = true :=
  Tree.checkToFrom_split_eq box11987_13_gram38_run box11987_13_gram38_left_eq box11987_13_gram38_right_eq box11987_13_gram39_checked box11987_13_gram48_checked

private def box11987_13_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_13_gram37_right.bind (run row11987Orientation.signs 32 0x84bab48084baa0b7b276b07590a48073407176b0a980b4808470713084ba82a570a550b880b5b07590a4a983407142a0a250713050b895a853a8a0b770a5b875a875b0758073607250728750))).map Grid.toRows)
private def box11987_13_gram49_run0 : Option (Grid 12) := box11987_13_gram49_run0Rows.map Grid.ofRows
private theorem box11987_13_gram49_run0_eq : (box11987_13_gram37_right.bind (run row11987Orientation.signs 32 0x84bab48084baa0b7b276b07590a48073407176b0a980b4808470713084ba82a570a550b880b5b07590a4a983407142a0a250713050b895a853a8a0b770a5b875a875b0758073607250728750)) = box11987_13_gram49_run0 := by decide +kernel

private def box11987_13_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_13_gram49_run0.bind (run row11987Orientation.signs 6 0x84bab48084baa0b7b276b075))).map Grid.toRows)
private def box11987_13_gram49_run32 : Option (Grid 12) := box11987_13_gram49_run32Rows.map Grid.ofRows
private theorem box11987_13_gram49_run32_eq : (box11987_13_gram49_run0.bind (run row11987Orientation.signs 6 0x84bab48084baa0b7b276b075)) = box11987_13_gram49_run32 := by decide +kernel

private theorem box11987_13_gram49_run : box11987_13_gram37_right.bind (run row11987Orientation.signs 38 0x84bab48084baa0b7b276b07590a48073407176b0a980b4808470713084ba82a570a550b880b5b07590a4a983407142a0a250713050b895a853a8a0b770a5b875a875b0758073607250728750) = box11987_13_gram49_run32 :=
  run_from_eq row11987Orientation.signs 32 6 0x84bab48084baa0b7b276b07590a48073407176b0a980b4808470713084ba82a570a550b880b5b07590a4a983407142a0a250713050b895a853a8a0b770a5b875a875b0758073607250728750 box11987_13_gram49_run0_eq (box11987_13_gram49_run32_eq)

private def box11987_13_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_13_gram49_run32 0 0 0 5 (127897708716668) false).map Grid.toRows)
private def box11987_13_gram49_left : Option (Grid 12) := box11987_13_gram49_leftRows.map Grid.ofRows
private theorem box11987_13_gram49_left_eq : splitChild? row11987Orientation.signs box11987_13_gram49_run32 0 0 0 5 (127897708716668) false = box11987_13_gram49_left := by decide +kernel

private def box11987_13_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_13_gram49_run32 0 0 0 5 (127897708716668) true).map Grid.toRows)
private def box11987_13_gram49_right : Option (Grid 12) := box11987_13_gram49_rightRows.map Grid.ofRows
private theorem box11987_13_gram49_right_eq : splitChild? row11987Orientation.signs box11987_13_gram49_run32 0 0 0 5 (127897708716668) true = box11987_13_gram49_right := by decide +kernel

private def box11987_13_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_13_gram49_left.bind (run row11987Orientation.signs 32 0x109491744092917290729742407192a097804250a940974074ba54ba429892b690b682a5b98592857285908460b2607240719580b48021708450b250a2508250713084ba74bab27680b582a570a57285b075a075908476b2b4808450b250a2508250))).map Grid.toRows)
private def box11987_13_gram50_run0 : Option (Grid 12) := box11987_13_gram50_run0Rows.map Grid.ofRows
private theorem box11987_13_gram50_run0_eq : (box11987_13_gram49_left.bind (run row11987Orientation.signs 32 0x109491744092917290729742407192a097804250a940974074ba54ba429892b690b682a5b98592857285908460b2607240719580b48021708450b250a2508250713084ba74bab27680b582a570a57285b075a075908476b2b4808450b250a2508250)) = box11987_13_gram50_run0 := by decide +kernel

private def box11987_13_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_13_gram50_run0.bind (run row11987Orientation.signs 17 0x109491744092917290729742407192a097804250a940974074ba54ba429892b690b6))).map Grid.toRows)
private def box11987_13_gram50_run32 : Option (Grid 12) := box11987_13_gram50_run32Rows.map Grid.ofRows
private theorem box11987_13_gram50_run32_eq : (box11987_13_gram50_run0.bind (run row11987Orientation.signs 17 0x109491744092917290729742407192a097804250a940974074ba54ba429892b690b6)) = box11987_13_gram50_run32 := by decide +kernel

private theorem box11987_13_gram50_run : box11987_13_gram49_left.bind (run row11987Orientation.signs 49 0x109491744092917290729742407192a097804250a940974074ba54ba429892b690b682a5b98592857285908460b2607240719580b48021708450b250a2508250713084ba74bab27680b582a570a57285b075a075908476b2b4808450b250a2508250) = box11987_13_gram50_run32 :=
  run_from_eq row11987Orientation.signs 32 17 0x109491744092917290729742407192a097804250a940974074ba54ba429892b690b682a5b98592857285908460b2607240719580b48021708450b250a2508250713084ba74bab27680b582a570a57285b075a075908476b2b4808450b250a2508250 box11987_13_gram50_run0_eq (box11987_13_gram50_run32_eq)

def box11987_13_gram50 : Tree 12 := .close 49 0x109491744092917290729742407192a097804250a940974074ba54ba429892b690b682a5b98592857285908460b2607240719580b48021708450b250a2508250713084ba74bab27680b582a570a57285b075a075908476b2b4808450b250a2508250
private theorem box11987_13_gram50_checked : box11987_13_gram50.checkToFrom row11987Orientation.signs (fun _ => false) box11987_13_gram49_left = true :=
  Tree.checkToFrom_close_eq box11987_13_gram50_run (by decide +kernel)

private def box11987_13_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_13_gram49_right.bind (run row11987Orientation.signs 1 0x7350))).map Grid.toRows)
private def box11987_13_gram51_run0 : Option (Grid 12) := box11987_13_gram51_run0Rows.map Grid.ofRows
private theorem box11987_13_gram51_run0_eq : (box11987_13_gram49_right.bind (run row11987Orientation.signs 1 0x7350)) = box11987_13_gram51_run0 := by decide +kernel

private theorem box11987_13_gram51_run : box11987_13_gram49_right.bind (run row11987Orientation.signs 1 0x7350) = box11987_13_gram51_run0 :=
  box11987_13_gram51_run0_eq

def box11987_13_gram51 : Tree 12 := .close 1 0x7350
private theorem box11987_13_gram51_checked : box11987_13_gram51.checkToFrom row11987Orientation.signs (fun _ => false) box11987_13_gram49_right = true :=
  Tree.checkToFrom_close_eq box11987_13_gram51_run (by decide +kernel)

def box11987_13_gram49 : Tree 12 := .split 38 0x84bab48084baa0b7b276b07590a48073407176b0a980b4808470713084ba82a570a550b880b5b07590a4a983407142a0a250713050b895a853a8a0b770a5b875a875b0758073607250728750 0 5 (127897708716668) box11987_13_gram50 box11987_13_gram51
private theorem box11987_13_gram49_checked : box11987_13_gram49.checkToFrom row11987Orientation.signs (fun _ => false) box11987_13_gram37_right = true :=
  Tree.checkToFrom_split_eq box11987_13_gram49_run box11987_13_gram49_left_eq box11987_13_gram49_right_eq box11987_13_gram50_checked box11987_13_gram51_checked

def box11987_13_gram37 : Tree 12 := .split 8 0x54808470b0754071b085a085b8758750 0 7 (69729529933525) box11987_13_gram38 box11987_13_gram49
theorem box11987_13_gram37_checked : box11987_13_gram37.checkToFrom row11987Orientation.signs (fun _ => false) box11987_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box11987_13_gram37_run box11987_13_gram37_left_eq box11987_13_gram37_right_eq box11987_13_gram38_checked box11987_13_gram49_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
