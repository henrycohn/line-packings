module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box03.Bounds

/-! # Gram checks for row 11663 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11663_3_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_3_gram32_right.bind (run row11663Orientation.signs 5 0x908393b6a3b763b7b263))).map Grid.toRows)
private def box11663_3_gram100_run0 : Option (Grid 12) := box11663_3_gram100_run0Rows.map Grid.ofRows
private theorem box11663_3_gram100_run0_eq : (box11663_3_gram32_right.bind (run row11663Orientation.signs 5 0x908393b6a3b763b7b263)) = box11663_3_gram100_run0 := by decide +kernel

private theorem box11663_3_gram100_run : box11663_3_gram32_right.bind (run row11663Orientation.signs 5 0x908393b6a3b763b7b263) = box11663_3_gram100_run0 :=
  box11663_3_gram100_run0_eq

private def box11663_3_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_3_gram100_run0 0 0 0 11 (128613756509692) false).map Grid.toRows)
private def box11663_3_gram100_left : Option (Grid 12) := box11663_3_gram100_leftRows.map Grid.ofRows
private theorem box11663_3_gram100_left_eq : splitChild? row11663Orientation.signs box11663_3_gram100_run0 0 0 0 11 (128613756509692) false = box11663_3_gram100_left := by decide +kernel

private def box11663_3_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_3_gram100_run0 0 0 0 11 (128613756509692) true).map Grid.toRows)
private def box11663_3_gram100_right : Option (Grid 12) := box11663_3_gram100_rightRows.map Grid.ofRows
private theorem box11663_3_gram100_right_eq : splitChild? row11663Orientation.signs box11663_3_gram100_run0 0 0 0 11 (128613756509692) true = box11663_3_gram100_right := by decide +kernel

private def box11663_3_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_3_gram100_left.bind (run row11663Orientation.signs 2 0x96b8b830))).map Grid.toRows)
private def box11663_3_gram101_run0 : Option (Grid 12) := box11663_3_gram101_run0Rows.map Grid.ofRows
private theorem box11663_3_gram101_run0_eq : (box11663_3_gram100_left.bind (run row11663Orientation.signs 2 0x96b8b830)) = box11663_3_gram101_run0 := by decide +kernel

private theorem box11663_3_gram101_run : box11663_3_gram100_left.bind (run row11663Orientation.signs 2 0x96b8b830) = box11663_3_gram101_run0 :=
  box11663_3_gram101_run0_eq

private def box11663_3_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_3_gram101_run0 0 0 8 11 (-65124275293560) false).map Grid.toRows)
private def box11663_3_gram101_left : Option (Grid 12) := box11663_3_gram101_leftRows.map Grid.ofRows
private theorem box11663_3_gram101_left_eq : splitChild? row11663Orientation.signs box11663_3_gram101_run0 0 0 8 11 (-65124275293560) false = box11663_3_gram101_left := by decide +kernel

private def box11663_3_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_3_gram101_run0 0 0 8 11 (-65124275293560) true).map Grid.toRows)
private def box11663_3_gram101_right : Option (Grid 12) := box11663_3_gram101_rightRows.map Grid.ofRows
private theorem box11663_3_gram101_right_eq : splitChild? row11663Orientation.signs box11663_3_gram101_run0 0 0 8 11 (-65124275293560) true = box11663_3_gram101_right := by decide +kernel

private def box11663_3_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_3_gram101_left.bind (run row11663Orientation.signs 18 0x60b8619881b391baa183ba73b3808170b830b130a3b8609882b690b687b370b3b083b380))).map Grid.toRows)
private def box11663_3_gram102_run0 : Option (Grid 12) := box11663_3_gram102_run0Rows.map Grid.ofRows
private theorem box11663_3_gram102_run0_eq : (box11663_3_gram101_left.bind (run row11663Orientation.signs 18 0x60b8619881b391baa183ba73b3808170b830b130a3b8609882b690b687b370b3b083b380)) = box11663_3_gram102_run0 := by decide +kernel

private theorem box11663_3_gram102_run : box11663_3_gram101_left.bind (run row11663Orientation.signs 18 0x60b8619881b391baa183ba73b3808170b830b130a3b8609882b690b687b370b3b083b380) = box11663_3_gram102_run0 :=
  box11663_3_gram102_run0_eq

private def box11663_3_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_3_gram102_run0 0 0 3 11 (133976909746031) false).map Grid.toRows)
private def box11663_3_gram102_left : Option (Grid 12) := box11663_3_gram102_leftRows.map Grid.ofRows
private theorem box11663_3_gram102_left_eq : splitChild? row11663Orientation.signs box11663_3_gram102_run0 0 0 3 11 (133976909746031) false = box11663_3_gram102_left := by decide +kernel

private def box11663_3_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_3_gram102_run0 0 0 3 11 (133976909746031) true).map Grid.toRows)
private def box11663_3_gram102_right : Option (Grid 12) := box11663_3_gram102_rightRows.map Grid.ofRows
private theorem box11663_3_gram102_right_eq : splitChild? row11663Orientation.signs box11663_3_gram102_run0 0 0 3 11 (133976909746031) true = box11663_3_gram102_right := by decide +kernel

private def box11663_3_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_3_gram102_left.bind (run row11663Orientation.signs 32 0xb286928672b37163216382b032b06170b28682b0b286603282b0b28682b032b0b28682b0b2864391932182b02130b286928682b032b0b28682b0b286519482b091b891b6b286607182b06170b83096b8b2867083807372637163603282b0619891b687b376b381b361b370b3b2633260b130))).map Grid.toRows)
private def box11663_3_gram103_run0 : Option (Grid 12) := box11663_3_gram103_run0Rows.map Grid.ofRows
private theorem box11663_3_gram103_run0_eq : (box11663_3_gram102_left.bind (run row11663Orientation.signs 32 0xb286928672b37163216382b032b06170b28682b0b286603282b0b28682b032b0b28682b0b2864391932182b02130b286928682b032b0b28682b0b286519482b091b891b6b286607182b06170b83096b8b2867083807372637163603282b0619891b687b376b381b361b370b3b2633260b130)) = box11663_3_gram103_run0 := by decide +kernel

private def box11663_3_gram103_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_3_gram103_run0.bind (run row11663Orientation.signs 25 0xb286928672b37163216382b032b06170b28682b0b286603282b0b28682b032b0b28682b0b2864391932182b02130b2869286))).map Grid.toRows)
private def box11663_3_gram103_run32 : Option (Grid 12) := box11663_3_gram103_run32Rows.map Grid.ofRows
private theorem box11663_3_gram103_run32_eq : (box11663_3_gram103_run0.bind (run row11663Orientation.signs 25 0xb286928672b37163216382b032b06170b28682b0b286603282b0b28682b032b0b28682b0b2864391932182b02130b2869286)) = box11663_3_gram103_run32 := by decide +kernel

private theorem box11663_3_gram103_run : box11663_3_gram102_left.bind (run row11663Orientation.signs 57 0xb286928672b37163216382b032b06170b28682b0b286603282b0b28682b032b0b28682b0b2864391932182b02130b286928682b032b0b28682b0b286519482b091b891b6b286607182b06170b83096b8b2867083807372637163603282b0619891b687b376b381b361b370b3b2633260b130) = box11663_3_gram103_run32 :=
  run_from_eq row11663Orientation.signs 32 25 0xb286928672b37163216382b032b06170b28682b0b286603282b0b28682b032b0b28682b0b2864391932182b02130b286928682b032b0b28682b0b286519482b091b891b6b286607182b06170b83096b8b2867083807372637163603282b0619891b687b376b381b361b370b3b2633260b130 box11663_3_gram103_run0_eq (box11663_3_gram103_run32_eq)

private def box11663_3_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_3_gram103_run32 0 0 8 11 (-85743172549751) false).map Grid.toRows)
private def box11663_3_gram103_left : Option (Grid 12) := box11663_3_gram103_leftRows.map Grid.ofRows
private theorem box11663_3_gram103_left_eq : splitChild? row11663Orientation.signs box11663_3_gram103_run32 0 0 8 11 (-85743172549751) false = box11663_3_gram103_left := by decide +kernel

private def box11663_3_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_3_gram103_run32 0 0 8 11 (-85743172549751) true).map Grid.toRows)
private def box11663_3_gram103_right : Option (Grid 12) := box11663_3_gram103_rightRows.map Grid.ofRows
private theorem box11663_3_gram103_right_eq : splitChild? row11663Orientation.signs box11663_3_gram103_run32 0 0 8 11 (-85743172549751) true = box11663_3_gram103_right := by decide +kernel

private def box11663_3_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_3_gram103_left.bind (run row11663Orientation.signs 1 0xb083))).map Grid.toRows)
private def box11663_3_gram104_run0 : Option (Grid 12) := box11663_3_gram104_run0Rows.map Grid.ofRows
private theorem box11663_3_gram104_run0_eq : (box11663_3_gram103_left.bind (run row11663Orientation.signs 1 0xb083)) = box11663_3_gram104_run0 := by decide +kernel

private theorem box11663_3_gram104_run : box11663_3_gram103_left.bind (run row11663Orientation.signs 1 0xb083) = box11663_3_gram104_run0 :=
  box11663_3_gram104_run0_eq

def box11663_3_gram104 : Tree 12 := .close 1 0xb083
private theorem box11663_3_gram104_checked : box11663_3_gram104.checkToFrom row11663Orientation.signs (fun _ => false) box11663_3_gram103_left = true :=
  Tree.checkToFrom_close_eq box11663_3_gram104_run (by decide +kernel)

private def box11663_3_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_3_gram103_right.bind (run row11663Orientation.signs 32 0x703171a55194716351635392a1529532653253417521932132b06170213053a7b2869286519472b3a293a18321639532603243617521932182b072b032b09380213064b996b8a3b892b891b890b860b853a7b2869286908321637521932182b032b02130))).map Grid.toRows)
private def box11663_3_gram105_run0 : Option (Grid 12) := box11663_3_gram105_run0Rows.map Grid.ofRows
private theorem box11663_3_gram105_run0_eq : (box11663_3_gram103_right.bind (run row11663Orientation.signs 32 0x703171a55194716351635392a1529532653253417521932132b06170213053a7b2869286519472b3a293a18321639532603243617521932182b072b032b09380213064b996b8a3b892b891b890b860b853a7b2869286908321637521932182b032b02130)) = box11663_3_gram105_run0 := by decide +kernel

private def box11663_3_gram105_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_3_gram105_run0.bind (run row11663Orientation.signs 18 0x703171a55194716351635392a1529532653253417521932132b06170213053a7b2869286))).map Grid.toRows)
private def box11663_3_gram105_run32 : Option (Grid 12) := box11663_3_gram105_run32Rows.map Grid.ofRows
private theorem box11663_3_gram105_run32_eq : (box11663_3_gram105_run0.bind (run row11663Orientation.signs 18 0x703171a55194716351635392a1529532653253417521932132b06170213053a7b2869286)) = box11663_3_gram105_run32 := by decide +kernel

private theorem box11663_3_gram105_run : box11663_3_gram103_right.bind (run row11663Orientation.signs 50 0x703171a55194716351635392a1529532653253417521932132b06170213053a7b2869286519472b3a293a18321639532603243617521932182b072b032b09380213064b996b8a3b892b891b890b860b853a7b2869286908321637521932182b032b02130) = box11663_3_gram105_run32 :=
  run_from_eq row11663Orientation.signs 32 18 0x703171a55194716351635392a1529532653253417521932132b06170213053a7b2869286519472b3a293a18321639532603243617521932182b072b032b09380213064b996b8a3b892b891b890b860b853a7b2869286908321637521932182b032b02130 box11663_3_gram105_run0_eq (box11663_3_gram105_run32_eq)

def box11663_3_gram105 : Tree 12 := .close 50 0x703171a55194716351635392a1529532653253417521932132b06170213053a7b2869286519472b3a293a18321639532603243617521932182b072b032b09380213064b996b8a3b892b891b890b860b853a7b2869286908321637521932182b032b02130
private theorem box11663_3_gram105_checked : box11663_3_gram105.checkToFrom row11663Orientation.signs (fun _ => false) box11663_3_gram103_right = true :=
  Tree.checkToFrom_close_eq box11663_3_gram105_run (by decide +kernel)

def box11663_3_gram103 : Tree 12 := .split 57 0xb286928672b37163216382b032b06170b28682b0b286603282b0b28682b032b0b28682b0b2864391932182b02130b286928682b032b0b28682b0b286519482b091b891b6b286607182b06170b83096b8b2867083807372637163603282b0619891b687b376b381b361b370b3b2633260b130 8 11 (-85743172549751) box11663_3_gram104 box11663_3_gram105
private theorem box11663_3_gram103_checked : box11663_3_gram103.checkToFrom row11663Orientation.signs (fun _ => false) box11663_3_gram102_left = true :=
  Tree.checkToFrom_split_eq box11663_3_gram103_run box11663_3_gram103_left_eq box11663_3_gram103_right_eq box11663_3_gram104_checked box11663_3_gram105_checked

private def box11663_3_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_3_gram102_right.bind (run row11663Orientation.signs 1 0xb083))).map Grid.toRows)
private def box11663_3_gram106_run0 : Option (Grid 12) := box11663_3_gram106_run0Rows.map Grid.ofRows
private theorem box11663_3_gram106_run0_eq : (box11663_3_gram102_right.bind (run row11663Orientation.signs 1 0xb083)) = box11663_3_gram106_run0 := by decide +kernel

private theorem box11663_3_gram106_run : box11663_3_gram102_right.bind (run row11663Orientation.signs 1 0xb083) = box11663_3_gram106_run0 :=
  box11663_3_gram106_run0_eq

def box11663_3_gram106 : Tree 12 := .close 1 0xb083
private theorem box11663_3_gram106_checked : box11663_3_gram106.checkToFrom row11663Orientation.signs (fun _ => false) box11663_3_gram102_right = true :=
  Tree.checkToFrom_close_eq box11663_3_gram106_run (by decide +kernel)

def box11663_3_gram102 : Tree 12 := .split 18 0x60b8619881b391baa183ba73b3808170b830b130a3b8609882b690b687b370b3b083b380 3 11 (133976909746031) box11663_3_gram103 box11663_3_gram106
private theorem box11663_3_gram102_checked : box11663_3_gram102.checkToFrom row11663Orientation.signs (fun _ => false) box11663_3_gram101_left = true :=
  Tree.checkToFrom_split_eq box11663_3_gram102_run box11663_3_gram102_left_eq box11663_3_gram102_right_eq box11663_3_gram103_checked box11663_3_gram106_checked

private def box11663_3_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_3_gram101_right.bind (run row11663Orientation.signs 32 0x84b964b996b8a3b893b860b8619890b6b28681b3b0836032403182b03290b4809380b130913084b990b6b896b2869286b376b083908360324361403176b082b03290b480938084b964b996b893b860b8619890b6b896b286928681b370b3b083908360324361403182b03290b4809380b1309130613084b964b996b893b860b8619882b690b6b896b2869286b37681b3b083908360324391403176b082b03290b4809380b130913096b893b860b890b6b896b2869286b37670b3b08390834391403176b082b09380913096b893b860b882b690b6b896b28670636032439182b0b38093803260913096b893b860b890b6b896b286b0839083603282b09380b260326096b893b860b890b6b89670b3b08390836032b380326096b893b860b8b896b0836032326096b860b8b896b08396b8b89696b8))).map Grid.toRows)
private def box11663_3_gram107_run0 : Option (Grid 12) := box11663_3_gram107_run0Rows.map Grid.ofRows
private theorem box11663_3_gram107_run0_eq : (box11663_3_gram101_right.bind (run row11663Orientation.signs 32 0x84b964b996b8a3b893b860b8619890b6b28681b3b0836032403182b03290b4809380b130913084b990b6b896b2869286b376b083908360324361403176b082b03290b480938084b964b996b893b860b8619890b6b896b286928681b370b3b083908360324361403182b03290b4809380b1309130613084b964b996b893b860b8619882b690b6b896b2869286b37681b3b083908360324391403176b082b03290b4809380b130913096b893b860b890b6b896b2869286b37670b3b08390834391403176b082b09380913096b893b860b882b690b6b896b28670636032439182b0b38093803260913096b893b860b890b6b896b286b0839083603282b09380b260326096b893b860b890b6b89670b3b08390836032b380326096b893b860b8b896b0836032326096b860b8b896b08396b8b89696b8)) = box11663_3_gram107_run0 := by decide +kernel

private def box11663_3_gram107_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_3_gram107_run0.bind (run row11663Orientation.signs 32 0x84b964b996b8a3b893b860b8619890b6b28681b3b0836032403182b03290b4809380b130913084b990b6b896b2869286b376b083908360324361403176b082b03290b480938084b964b996b893b860b8619890b6b896b286928681b370b3b083908360324361403182b03290b4809380b1309130613084b964b996b893b860b8619882b690b6b896b2869286b37681b3b083908360324391403176b082b03290b4809380b130913096b893b860b890b6b896b2869286b37670b3b08390834391403176b082b09380913096b893b860b882b690b6b896b28670636032439182b0b38093803260913096b893b860b890b6b896b286))).map Grid.toRows)
private def box11663_3_gram107_run32 : Option (Grid 12) := box11663_3_gram107_run32Rows.map Grid.ofRows
private theorem box11663_3_gram107_run32_eq : (box11663_3_gram107_run0.bind (run row11663Orientation.signs 32 0x84b964b996b8a3b893b860b8619890b6b28681b3b0836032403182b03290b4809380b130913084b990b6b896b2869286b376b083908360324361403176b082b03290b480938084b964b996b893b860b8619890b6b896b286928681b370b3b083908360324361403182b03290b4809380b1309130613084b964b996b893b860b8619882b690b6b896b2869286b37681b3b083908360324391403176b082b03290b4809380b130913096b893b860b890b6b896b2869286b37670b3b08390834391403176b082b09380913096b893b860b882b690b6b896b28670636032439182b0b38093803260913096b893b860b890b6b896b286)) = box11663_3_gram107_run32 := by decide +kernel

private def box11663_3_gram107_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_3_gram107_run32.bind (run row11663Orientation.signs 32 0x84b964b996b8a3b893b860b8619890b6b28681b3b0836032403182b03290b4809380b130913084b990b6b896b2869286b376b083908360324361403176b082b03290b480938084b964b996b893b860b8619890b6b896b286928681b370b3b083908360324361403182b03290b4809380b1309130613084b964b996b893b860b8619882b690b6b896b2869286b37681b3b083908360324391403176b082b03290b4809380b130913096b893b860b890b6b896b286))).map Grid.toRows)
private def box11663_3_gram107_run64 : Option (Grid 12) := box11663_3_gram107_run64Rows.map Grid.ofRows
private theorem box11663_3_gram107_run64_eq : (box11663_3_gram107_run32.bind (run row11663Orientation.signs 32 0x84b964b996b8a3b893b860b8619890b6b28681b3b0836032403182b03290b4809380b130913084b990b6b896b2869286b376b083908360324361403176b082b03290b480938084b964b996b893b860b8619890b6b896b286928681b370b3b083908360324361403182b03290b4809380b1309130613084b964b996b893b860b8619882b690b6b896b2869286b37681b3b083908360324391403176b082b03290b4809380b130913096b893b860b890b6b896b286)) = box11663_3_gram107_run64 := by decide +kernel

private def box11663_3_gram107_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_3_gram107_run64.bind (run row11663Orientation.signs 32 0x84b964b996b8a3b893b860b8619890b6b28681b3b0836032403182b03290b4809380b130913084b990b6b896b2869286b376b083908360324361403176b082b03290b480938084b964b996b893b860b8619890b6b896b286928681b370b3b083908360324361403182b03290b4809380b1309130))).map Grid.toRows)
private def box11663_3_gram107_run96 : Option (Grid 12) := box11663_3_gram107_run96Rows.map Grid.ofRows
private theorem box11663_3_gram107_run96_eq : (box11663_3_gram107_run64.bind (run row11663Orientation.signs 32 0x84b964b996b8a3b893b860b8619890b6b28681b3b0836032403182b03290b4809380b130913084b990b6b896b2869286b376b083908360324361403176b082b03290b480938084b964b996b893b860b8619890b6b896b286928681b370b3b083908360324361403182b03290b4809380b1309130)) = box11663_3_gram107_run96 := by decide +kernel

private def box11663_3_gram107_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_3_gram107_run96.bind (run row11663Orientation.signs 26 0x84b964b996b8a3b893b860b8619890b6b28681b3b0836032403182b03290b4809380b130913084b990b6b896b2869286b376b083))).map Grid.toRows)
private def box11663_3_gram107_run128 : Option (Grid 12) := box11663_3_gram107_run128Rows.map Grid.ofRows
private theorem box11663_3_gram107_run128_eq : (box11663_3_gram107_run96.bind (run row11663Orientation.signs 26 0x84b964b996b8a3b893b860b8619890b6b28681b3b0836032403182b03290b4809380b130913084b990b6b896b2869286b376b083)) = box11663_3_gram107_run128 := by decide +kernel

private theorem box11663_3_gram107_run : box11663_3_gram101_right.bind (run row11663Orientation.signs 154 0x84b964b996b8a3b893b860b8619890b6b28681b3b0836032403182b03290b4809380b130913084b990b6b896b2869286b376b083908360324361403176b082b03290b480938084b964b996b893b860b8619890b6b896b286928681b370b3b083908360324361403182b03290b4809380b1309130613084b964b996b893b860b8619882b690b6b896b2869286b37681b3b083908360324391403176b082b03290b4809380b130913096b893b860b890b6b896b2869286b37670b3b08390834391403176b082b09380913096b893b860b882b690b6b896b28670636032439182b0b38093803260913096b893b860b890b6b896b286b0839083603282b09380b260326096b893b860b890b6b89670b3b08390836032b380326096b893b860b8b896b0836032326096b860b8b896b08396b8b89696b8) = box11663_3_gram107_run128 :=
  run_from_eq row11663Orientation.signs 32 122 0x84b964b996b8a3b893b860b8619890b6b28681b3b0836032403182b03290b4809380b130913084b990b6b896b2869286b376b083908360324361403176b082b03290b480938084b964b996b893b860b8619890b6b896b286928681b370b3b083908360324361403182b03290b4809380b1309130613084b964b996b893b860b8619882b690b6b896b2869286b37681b3b083908360324391403176b082b03290b4809380b130913096b893b860b890b6b896b2869286b37670b3b08390834391403176b082b09380913096b893b860b882b690b6b896b28670636032439182b0b38093803260913096b893b860b890b6b896b286b0839083603282b09380b260326096b893b860b890b6b89670b3b08390836032b380326096b893b860b8b896b0836032326096b860b8b896b08396b8b89696b8 box11663_3_gram107_run0_eq (run_from_eq row11663Orientation.signs 32 90 0x84b964b996b8a3b893b860b8619890b6b28681b3b0836032403182b03290b4809380b130913084b990b6b896b2869286b376b083908360324361403176b082b03290b480938084b964b996b893b860b8619890b6b896b286928681b370b3b083908360324361403182b03290b4809380b1309130613084b964b996b893b860b8619882b690b6b896b2869286b37681b3b083908360324391403176b082b03290b4809380b130913096b893b860b890b6b896b2869286b37670b3b08390834391403176b082b09380913096b893b860b882b690b6b896b28670636032439182b0b38093803260913096b893b860b890b6b896b286 box11663_3_gram107_run32_eq (run_from_eq row11663Orientation.signs 32 58 0x84b964b996b8a3b893b860b8619890b6b28681b3b0836032403182b03290b4809380b130913084b990b6b896b2869286b376b083908360324361403176b082b03290b480938084b964b996b893b860b8619890b6b896b286928681b370b3b083908360324361403182b03290b4809380b1309130613084b964b996b893b860b8619882b690b6b896b2869286b37681b3b083908360324391403176b082b03290b4809380b130913096b893b860b890b6b896b286 box11663_3_gram107_run64_eq (run_from_eq row11663Orientation.signs 32 26 0x84b964b996b8a3b893b860b8619890b6b28681b3b0836032403182b03290b4809380b130913084b990b6b896b2869286b376b083908360324361403176b082b03290b480938084b964b996b893b860b8619890b6b896b286928681b370b3b083908360324361403182b03290b4809380b1309130 box11663_3_gram107_run96_eq (box11663_3_gram107_run128_eq))))

private def box11663_3_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_3_gram107_run128 0 0 3 11 (137607258843355) false).map Grid.toRows)
private def box11663_3_gram107_left : Option (Grid 12) := box11663_3_gram107_leftRows.map Grid.ofRows
private theorem box11663_3_gram107_left_eq : splitChild? row11663Orientation.signs box11663_3_gram107_run128 0 0 3 11 (137607258843355) false = box11663_3_gram107_left := by decide +kernel

private def box11663_3_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_3_gram107_run128 0 0 3 11 (137607258843355) true).map Grid.toRows)
private def box11663_3_gram107_right : Option (Grid 12) := box11663_3_gram107_rightRows.map Grid.ofRows
private theorem box11663_3_gram107_right_eq : splitChild? row11663Orientation.signs box11663_3_gram107_run128 0 0 3 11 (137607258843355) true = box11663_3_gram107_right := by decide +kernel

private def box11663_3_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_3_gram107_left.bind (run row11663Orientation.signs 32 0xa2544263a490a2903290a98093404310421064b993b8a0b890b6928680b34093b083ba73b463a092a06260329041403182b032b0b48093802130431064b996b8a3b860b882b690b6b896b286a28692864093b083406360324361403182b032b0b4809380617064b9a6b896b893b860b8619882b690b6b896b28676b381b380b370b3a6939083ba7370636032436182b032b08490b480b13091306130))).map Grid.toRows)
private def box11663_3_gram108_run0 : Option (Grid 12) := box11663_3_gram108_run0Rows.map Grid.ofRows
private theorem box11663_3_gram108_run0_eq : (box11663_3_gram107_left.bind (run row11663Orientation.signs 32 0xa2544263a490a2903290a98093404310421064b993b8a0b890b6928680b34093b083ba73b463a092a06260329041403182b032b0b48093802130431064b996b8a3b860b882b690b6b896b286a28692864093b083406360324361403182b032b0b4809380617064b9a6b896b893b860b8619882b690b6b896b28676b381b380b370b3a6939083ba7370636032436182b032b08490b480b13091306130)) = box11663_3_gram108_run0 := by decide +kernel

private def box11663_3_gram108_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_3_gram108_run0.bind (run row11663Orientation.signs 32 0xa2544263a490a2903290a98093404310421064b993b8a0b890b6928680b34093b083ba73b463a092a06260329041403182b032b0b48093802130431064b996b8a3b860b882b690b6b896b286a28692864093b0834063603243614031))).map Grid.toRows)
private def box11663_3_gram108_run32 : Option (Grid 12) := box11663_3_gram108_run32Rows.map Grid.ofRows
private theorem box11663_3_gram108_run32_eq : (box11663_3_gram108_run0.bind (run row11663Orientation.signs 32 0xa2544263a490a2903290a98093404310421064b993b8a0b890b6928680b34093b083ba73b463a092a06260329041403182b032b0b48093802130431064b996b8a3b860b882b690b6b896b286a28692864093b0834063603243614031)) = box11663_3_gram108_run32 := by decide +kernel

private def box11663_3_gram108_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_3_gram108_run32.bind (run row11663Orientation.signs 14 0xa2544263a490a2903290a98093404310421064b993b8a0b890b69286))).map Grid.toRows)
private def box11663_3_gram108_run64 : Option (Grid 12) := box11663_3_gram108_run64Rows.map Grid.ofRows
private theorem box11663_3_gram108_run64_eq : (box11663_3_gram108_run32.bind (run row11663Orientation.signs 14 0xa2544263a490a2903290a98093404310421064b993b8a0b890b69286)) = box11663_3_gram108_run64 := by decide +kernel

private theorem box11663_3_gram108_run : box11663_3_gram107_left.bind (run row11663Orientation.signs 78 0xa2544263a490a2903290a98093404310421064b993b8a0b890b6928680b34093b083ba73b463a092a06260329041403182b032b0b48093802130431064b996b8a3b860b882b690b6b896b286a28692864093b083406360324361403182b032b0b4809380617064b9a6b896b893b860b8619882b690b6b896b28676b381b380b370b3a6939083ba7370636032436182b032b08490b480b13091306130) = box11663_3_gram108_run64 :=
  run_from_eq row11663Orientation.signs 32 46 0xa2544263a490a2903290a98093404310421064b993b8a0b890b6928680b34093b083ba73b463a092a06260329041403182b032b0b48093802130431064b996b8a3b860b882b690b6b896b286a28692864093b083406360324361403182b032b0b4809380617064b9a6b896b893b860b8619882b690b6b896b28676b381b380b370b3a6939083ba7370636032436182b032b08490b480b13091306130 box11663_3_gram108_run0_eq (run_from_eq row11663Orientation.signs 32 14 0xa2544263a490a2903290a98093404310421064b993b8a0b890b6928680b34093b083ba73b463a092a06260329041403182b032b0b48093802130431064b996b8a3b860b882b690b6b896b286a28692864093b0834063603243614031 box11663_3_gram108_run32_eq (box11663_3_gram108_run64_eq))

def box11663_3_gram108 : Tree 12 := .close 78 0xa2544263a490a2903290a98093404310421064b993b8a0b890b6928680b34093b083ba73b463a092a06260329041403182b032b0b48093802130431064b996b8a3b860b882b690b6b896b286a28692864093b083406360324361403182b032b0b4809380617064b9a6b896b893b860b8619882b690b6b896b28676b381b380b370b3a6939083ba7370636032436182b032b08490b480b13091306130
private theorem box11663_3_gram108_checked : box11663_3_gram108.checkToFrom row11663Orientation.signs (fun _ => false) box11663_3_gram107_left = true :=
  Tree.checkToFrom_close_eq box11663_3_gram108_run (by decide +kernel)

private def box11663_3_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_3_gram107_right.bind (run row11663Orientation.signs 1 0xb083))).map Grid.toRows)
private def box11663_3_gram109_run0 : Option (Grid 12) := box11663_3_gram109_run0Rows.map Grid.ofRows
private theorem box11663_3_gram109_run0_eq : (box11663_3_gram107_right.bind (run row11663Orientation.signs 1 0xb083)) = box11663_3_gram109_run0 := by decide +kernel

private theorem box11663_3_gram109_run : box11663_3_gram107_right.bind (run row11663Orientation.signs 1 0xb083) = box11663_3_gram109_run0 :=
  box11663_3_gram109_run0_eq

def box11663_3_gram109 : Tree 12 := .close 1 0xb083
private theorem box11663_3_gram109_checked : box11663_3_gram109.checkToFrom row11663Orientation.signs (fun _ => false) box11663_3_gram107_right = true :=
  Tree.checkToFrom_close_eq box11663_3_gram109_run (by decide +kernel)

def box11663_3_gram107 : Tree 12 := .split 154 0x84b964b996b8a3b893b860b8619890b6b28681b3b0836032403182b03290b4809380b130913084b990b6b896b2869286b376b083908360324361403176b082b03290b480938084b964b996b893b860b8619890b6b896b286928681b370b3b083908360324361403182b03290b4809380b1309130613084b964b996b893b860b8619882b690b6b896b2869286b37681b3b083908360324391403176b082b03290b4809380b130913096b893b860b890b6b896b2869286b37670b3b08390834391403176b082b09380913096b893b860b882b690b6b896b28670636032439182b0b38093803260913096b893b860b890b6b896b286b0839083603282b09380b260326096b893b860b890b6b89670b3b08390836032b380326096b893b860b8b896b0836032326096b860b8b896b08396b8b89696b8 3 11 (137607258843355) box11663_3_gram108 box11663_3_gram109
private theorem box11663_3_gram107_checked : box11663_3_gram107.checkToFrom row11663Orientation.signs (fun _ => false) box11663_3_gram101_right = true :=
  Tree.checkToFrom_split_eq box11663_3_gram107_run box11663_3_gram107_left_eq box11663_3_gram107_right_eq box11663_3_gram108_checked box11663_3_gram109_checked

def box11663_3_gram101 : Tree 12 := .split 2 0x96b8b830 8 11 (-65124275293560) box11663_3_gram102 box11663_3_gram107
private theorem box11663_3_gram101_checked : box11663_3_gram101.checkToFrom row11663Orientation.signs (fun _ => false) box11663_3_gram100_left = true :=
  Tree.checkToFrom_split_eq box11663_3_gram101_run box11663_3_gram101_left_eq box11663_3_gram101_right_eq box11663_3_gram102_checked box11663_3_gram107_checked

private theorem box11663_3_gram110_run : box11663_3_gram100_right.bind (run row11663Orientation.signs 0 0x0) = box11663_3_gram100_right :=
  run_from_zero row11663Orientation.signs 0 box11663_3_gram100_right

private def box11663_3_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_3_gram100_right 0 0 8 11 (-74632971071320) false).map Grid.toRows)
private def box11663_3_gram110_left : Option (Grid 12) := box11663_3_gram110_leftRows.map Grid.ofRows
private theorem box11663_3_gram110_left_eq : splitChild? row11663Orientation.signs box11663_3_gram100_right 0 0 8 11 (-74632971071320) false = box11663_3_gram110_left := by decide +kernel

private def box11663_3_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_3_gram100_right 0 0 8 11 (-74632971071320) true).map Grid.toRows)
private def box11663_3_gram110_right : Option (Grid 12) := box11663_3_gram110_rightRows.map Grid.ofRows
private theorem box11663_3_gram110_right_eq : splitChild? row11663Orientation.signs box11663_3_gram100_right 0 0 8 11 (-74632971071320) true = box11663_3_gram110_right := by decide +kernel

private def box11663_3_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_3_gram110_left.bind (run row11663Orientation.signs 1 0x82b6))).map Grid.toRows)
private def box11663_3_gram111_run0 : Option (Grid 12) := box11663_3_gram111_run0Rows.map Grid.ofRows
private theorem box11663_3_gram111_run0_eq : (box11663_3_gram110_left.bind (run row11663Orientation.signs 1 0x82b6)) = box11663_3_gram111_run0 := by decide +kernel

private theorem box11663_3_gram111_run : box11663_3_gram110_left.bind (run row11663Orientation.signs 1 0x82b6) = box11663_3_gram111_run0 :=
  box11663_3_gram111_run0_eq

private def box11663_3_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_3_gram111_run0 0 0 0 11 (166939691637968) false).map Grid.toRows)
private def box11663_3_gram111_left : Option (Grid 12) := box11663_3_gram111_leftRows.map Grid.ofRows
private theorem box11663_3_gram111_left_eq : splitChild? row11663Orientation.signs box11663_3_gram111_run0 0 0 0 11 (166939691637968) false = box11663_3_gram111_left := by decide +kernel

private def box11663_3_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_3_gram111_run0 0 0 0 11 (166939691637968) true).map Grid.toRows)
private def box11663_3_gram111_right : Option (Grid 12) := box11663_3_gram111_rightRows.map Grid.ofRows
private theorem box11663_3_gram111_right_eq : splitChild? row11663Orientation.signs box11663_3_gram111_run0 0 0 0 11 (166939691637968) true = box11663_3_gram111_right := by decide +kernel

private theorem box11663_3_gram112_run : box11663_3_gram111_left.bind (run row11663Orientation.signs 0 0x0) = box11663_3_gram111_left :=
  run_from_zero row11663Orientation.signs 0 box11663_3_gram111_left

private def box11663_3_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_3_gram111_left 0 0 8 11 (-101211889490419) false).map Grid.toRows)
private def box11663_3_gram112_left : Option (Grid 12) := box11663_3_gram112_leftRows.map Grid.ofRows
private theorem box11663_3_gram112_left_eq : splitChild? row11663Orientation.signs box11663_3_gram111_left 0 0 8 11 (-101211889490419) false = box11663_3_gram112_left := by decide +kernel

private def box11663_3_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_3_gram111_left 0 0 8 11 (-101211889490419) true).map Grid.toRows)
private def box11663_3_gram112_right : Option (Grid 12) := box11663_3_gram112_rightRows.map Grid.ofRows
private theorem box11663_3_gram112_right_eq : splitChild? row11663Orientation.signs box11663_3_gram111_left 0 0 8 11 (-101211889490419) true = box11663_3_gram112_right := by decide +kernel

private def box11663_3_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_3_gram112_left.bind (run row11663Orientation.signs 1 0xb083))).map Grid.toRows)
private def box11663_3_gram113_run0 : Option (Grid 12) := box11663_3_gram113_run0Rows.map Grid.ofRows
private theorem box11663_3_gram113_run0_eq : (box11663_3_gram112_left.bind (run row11663Orientation.signs 1 0xb083)) = box11663_3_gram113_run0 := by decide +kernel

private theorem box11663_3_gram113_run : box11663_3_gram112_left.bind (run row11663Orientation.signs 1 0xb083) = box11663_3_gram113_run0 :=
  box11663_3_gram113_run0_eq

def box11663_3_gram113 : Tree 12 := .close 1 0xb083
private theorem box11663_3_gram113_checked : box11663_3_gram113.checkToFrom row11663Orientation.signs (fun _ => false) box11663_3_gram112_left = true :=
  Tree.checkToFrom_close_eq box11663_3_gram113_run (by decide +kernel)

private def box11663_3_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_3_gram112_right.bind (run row11663Orientation.signs 2 0x96b8a3b8))).map Grid.toRows)
private def box11663_3_gram114_run0 : Option (Grid 12) := box11663_3_gram114_run0Rows.map Grid.ofRows
private theorem box11663_3_gram114_run0_eq : (box11663_3_gram112_right.bind (run row11663Orientation.signs 2 0x96b8a3b8)) = box11663_3_gram114_run0 := by decide +kernel

private theorem box11663_3_gram114_run : box11663_3_gram112_right.bind (run row11663Orientation.signs 2 0x96b8a3b8) = box11663_3_gram114_run0 :=
  box11663_3_gram114_run0_eq

private def box11663_3_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_3_gram114_run0 0 0 3 11 (136607266774481) false).map Grid.toRows)
private def box11663_3_gram114_left : Option (Grid 12) := box11663_3_gram114_leftRows.map Grid.ofRows
private theorem box11663_3_gram114_left_eq : splitChild? row11663Orientation.signs box11663_3_gram114_run0 0 0 3 11 (136607266774481) false = box11663_3_gram114_left := by decide +kernel

private def box11663_3_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_3_gram114_run0 0 0 3 11 (136607266774481) true).map Grid.toRows)
private def box11663_3_gram114_right : Option (Grid 12) := box11663_3_gram114_rightRows.map Grid.ofRows
private theorem box11663_3_gram114_right_eq : splitChild? row11663Orientation.signs box11663_3_gram114_run0 0 0 3 11 (136607266774481) true = box11663_3_gram114_right := by decide +kernel

private def box11663_3_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_3_gram114_left.bind (run row11663Orientation.signs 32 0x51947163439191b86198813080b66132603232b0b280213080b6b263603282b032b0b26332b0b26332b0613091baa1837083b26332b0b26060b887b376b381b360b3ba73603232b0b130))).map Grid.toRows)
private def box11663_3_gram115_run0 : Option (Grid 12) := box11663_3_gram115_run0Rows.map Grid.ofRows
private theorem box11663_3_gram115_run0_eq : (box11663_3_gram114_left.bind (run row11663Orientation.signs 32 0x51947163439191b86198813080b66132603232b0b280213080b6b263603282b032b0b26332b0b26332b0613091baa1837083b26332b0b26060b887b376b381b360b3ba73603232b0b130)) = box11663_3_gram115_run0 := by decide +kernel

private def box11663_3_gram115_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_3_gram115_run0.bind (run row11663Orientation.signs 5 0x51947163439191b86198))).map Grid.toRows)
private def box11663_3_gram115_run32 : Option (Grid 12) := box11663_3_gram115_run32Rows.map Grid.ofRows
private theorem box11663_3_gram115_run32_eq : (box11663_3_gram115_run0.bind (run row11663Orientation.signs 5 0x51947163439191b86198)) = box11663_3_gram115_run32 := by decide +kernel

private theorem box11663_3_gram115_run : box11663_3_gram114_left.bind (run row11663Orientation.signs 37 0x51947163439191b86198813080b66132603232b0b280213080b6b263603282b032b0b26332b0b26332b0613091baa1837083b26332b0b26060b887b376b381b360b3ba73603232b0b130) = box11663_3_gram115_run32 :=
  run_from_eq row11663Orientation.signs 32 5 0x51947163439191b86198813080b66132603232b0b280213080b6b263603282b032b0b26332b0b26332b0613091baa1837083b26332b0b26060b887b376b381b360b3ba73603232b0b130 box11663_3_gram115_run0_eq (box11663_3_gram115_run32_eq)

private def box11663_3_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_3_gram115_run32 0 0 0 11 (147776724073830) false).map Grid.toRows)
private def box11663_3_gram115_left : Option (Grid 12) := box11663_3_gram115_leftRows.map Grid.ofRows
private theorem box11663_3_gram115_left_eq : splitChild? row11663Orientation.signs box11663_3_gram115_run32 0 0 0 11 (147776724073830) false = box11663_3_gram115_left := by decide +kernel

private def box11663_3_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_3_gram115_run32 0 0 0 11 (147776724073830) true).map Grid.toRows)
private def box11663_3_gram115_right : Option (Grid 12) := box11663_3_gram115_rightRows.map Grid.ofRows
private theorem box11663_3_gram115_right_eq : splitChild? row11663Orientation.signs box11663_3_gram115_run32 0 0 0 11 (147776724073830) true = box11663_3_gram115_right := by decide +kernel

private def box11663_3_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_3_gram115_left.bind (run row11663Orientation.signs 32 0x9054409350625042953265324031932132b093802130431090b8409853a780b6b2869286b08642a5a29342939083926321636032843192318231403175219321432172b032b093808130213061b890b860b892b690b680b6b28642a570b3a2832183726371636132603276b182b032b0b280b130))).map Grid.toRows)
private def box11663_3_gram116_run0 : Option (Grid 12) := box11663_3_gram116_run0Rows.map Grid.ofRows
private theorem box11663_3_gram116_run0_eq : (box11663_3_gram115_left.bind (run row11663Orientation.signs 32 0x9054409350625042953265324031932132b093802130431090b8409853a780b6b2869286b08642a5a29342939083926321636032843192318231403175219321432172b032b093808130213061b890b860b892b690b680b6b28642a570b3a2832183726371636132603276b182b032b0b280b130)) = box11663_3_gram116_run0 := by decide +kernel

private def box11663_3_gram116_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_3_gram116_run0.bind (run row11663Orientation.signs 26 0x9054409350625042953265324031932132b093802130431090b8409853a780b6b2869286b08642a5a29342939083926321636032))).map Grid.toRows)
private def box11663_3_gram116_run32 : Option (Grid 12) := box11663_3_gram116_run32Rows.map Grid.ofRows
private theorem box11663_3_gram116_run32_eq : (box11663_3_gram116_run0.bind (run row11663Orientation.signs 26 0x9054409350625042953265324031932132b093802130431090b8409853a780b6b2869286b08642a5a29342939083926321636032)) = box11663_3_gram116_run32 := by decide +kernel

private theorem box11663_3_gram116_run : box11663_3_gram115_left.bind (run row11663Orientation.signs 58 0x9054409350625042953265324031932132b093802130431090b8409853a780b6b2869286b08642a5a29342939083926321636032843192318231403175219321432172b032b093808130213061b890b860b892b690b680b6b28642a570b3a2832183726371636132603276b182b032b0b280b130) = box11663_3_gram116_run32 :=
  run_from_eq row11663Orientation.signs 32 26 0x9054409350625042953265324031932132b093802130431090b8409853a780b6b2869286b08642a5a29342939083926321636032843192318231403175219321432172b032b093808130213061b890b860b892b690b680b6b28642a570b3a2832183726371636132603276b182b032b0b280b130 box11663_3_gram116_run0_eq (box11663_3_gram116_run32_eq)

def box11663_3_gram116 : Tree 12 := .close 58 0x9054409350625042953265324031932132b093802130431090b8409853a780b6b2869286b08642a5a29342939083926321636032843192318231403175219321432172b032b093808130213061b890b860b892b690b680b6b28642a570b3a2832183726371636132603276b182b032b0b280b130
private theorem box11663_3_gram116_checked : box11663_3_gram116.checkToFrom row11663Orientation.signs (fun _ => false) box11663_3_gram115_left = true :=
  Tree.checkToFrom_close_eq box11663_3_gram116_run (by decide +kernel)

private def box11663_3_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_3_gram115_right.bind (run row11663Orientation.signs 12 0xb08660826032823132b0b280213021b882b632b0b230b130))).map Grid.toRows)
private def box11663_3_gram117_run0 : Option (Grid 12) := box11663_3_gram117_run0Rows.map Grid.ofRows
private theorem box11663_3_gram117_run0_eq : (box11663_3_gram115_right.bind (run row11663Orientation.signs 12 0xb08660826032823132b0b280213021b882b632b0b230b130)) = box11663_3_gram117_run0 := by decide +kernel

private theorem box11663_3_gram117_run : box11663_3_gram115_right.bind (run row11663Orientation.signs 12 0xb08660826032823132b0b280213021b882b632b0b230b130) = box11663_3_gram117_run0 :=
  box11663_3_gram117_run0_eq

def box11663_3_gram117 : Tree 12 := .close 12 0xb08660826032823132b0b280213021b882b632b0b230b130
private theorem box11663_3_gram117_checked : box11663_3_gram117.checkToFrom row11663Orientation.signs (fun _ => false) box11663_3_gram115_right = true :=
  Tree.checkToFrom_close_eq box11663_3_gram117_run (by decide +kernel)

def box11663_3_gram115 : Tree 12 := .split 37 0x51947163439191b86198813080b66132603232b0b280213080b6b263603282b032b0b26332b0b26332b0613091baa1837083b26332b0b26060b887b376b381b360b3ba73603232b0b130 0 11 (147776724073830) box11663_3_gram116 box11663_3_gram117
private theorem box11663_3_gram115_checked : box11663_3_gram115.checkToFrom row11663Orientation.signs (fun _ => false) box11663_3_gram114_left = true :=
  Tree.checkToFrom_split_eq box11663_3_gram115_run box11663_3_gram115_left_eq box11663_3_gram115_right_eq box11663_3_gram116_checked box11663_3_gram117_checked

private def box11663_3_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_3_gram114_right.bind (run row11663Orientation.signs 1 0xb083))).map Grid.toRows)
private def box11663_3_gram118_run0 : Option (Grid 12) := box11663_3_gram118_run0Rows.map Grid.ofRows
private theorem box11663_3_gram118_run0_eq : (box11663_3_gram114_right.bind (run row11663Orientation.signs 1 0xb083)) = box11663_3_gram118_run0 := by decide +kernel

private theorem box11663_3_gram118_run : box11663_3_gram114_right.bind (run row11663Orientation.signs 1 0xb083) = box11663_3_gram118_run0 :=
  box11663_3_gram118_run0_eq

def box11663_3_gram118 : Tree 12 := .close 1 0xb083
private theorem box11663_3_gram118_checked : box11663_3_gram118.checkToFrom row11663Orientation.signs (fun _ => false) box11663_3_gram114_right = true :=
  Tree.checkToFrom_close_eq box11663_3_gram118_run (by decide +kernel)

def box11663_3_gram114 : Tree 12 := .split 2 0x96b8a3b8 3 11 (136607266774481) box11663_3_gram115 box11663_3_gram118
private theorem box11663_3_gram114_checked : box11663_3_gram114.checkToFrom row11663Orientation.signs (fun _ => false) box11663_3_gram112_right = true :=
  Tree.checkToFrom_split_eq box11663_3_gram114_run box11663_3_gram114_left_eq box11663_3_gram114_right_eq box11663_3_gram115_checked box11663_3_gram118_checked

def box11663_3_gram112 : Tree 12 := .split 0 0x0 8 11 (-101211889490419) box11663_3_gram113 box11663_3_gram114
private theorem box11663_3_gram112_checked : box11663_3_gram112.checkToFrom row11663Orientation.signs (fun _ => false) box11663_3_gram111_left = true :=
  Tree.checkToFrom_split_eq box11663_3_gram112_run box11663_3_gram112_left_eq box11663_3_gram112_right_eq box11663_3_gram113_checked box11663_3_gram114_checked

private theorem box11663_3_gram119_run : box11663_3_gram111_right.bind (run row11663Orientation.signs 0 0x0) = box11663_3_gram111_right :=
  run_from_zero row11663Orientation.signs 0 box11663_3_gram111_right

private def box11663_3_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_3_gram111_right 0 0 8 11 (-101211889490419) false).map Grid.toRows)
private def box11663_3_gram119_left : Option (Grid 12) := box11663_3_gram119_leftRows.map Grid.ofRows
private theorem box11663_3_gram119_left_eq : splitChild? row11663Orientation.signs box11663_3_gram111_right 0 0 8 11 (-101211889490419) false = box11663_3_gram119_left := by decide +kernel

private def box11663_3_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_3_gram111_right 0 0 8 11 (-101211889490419) true).map Grid.toRows)
private def box11663_3_gram119_right : Option (Grid 12) := box11663_3_gram119_rightRows.map Grid.ofRows
private theorem box11663_3_gram119_right_eq : splitChild? row11663Orientation.signs box11663_3_gram111_right 0 0 8 11 (-101211889490419) true = box11663_3_gram119_right := by decide +kernel

private def box11663_3_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_3_gram119_left.bind (run row11663Orientation.signs 1 0xb083))).map Grid.toRows)
private def box11663_3_gram120_run0 : Option (Grid 12) := box11663_3_gram120_run0Rows.map Grid.ofRows
private theorem box11663_3_gram120_run0_eq : (box11663_3_gram119_left.bind (run row11663Orientation.signs 1 0xb083)) = box11663_3_gram120_run0 := by decide +kernel

private theorem box11663_3_gram120_run : box11663_3_gram119_left.bind (run row11663Orientation.signs 1 0xb083) = box11663_3_gram120_run0 :=
  box11663_3_gram120_run0_eq

def box11663_3_gram120 : Tree 12 := .close 1 0xb083
private theorem box11663_3_gram120_checked : box11663_3_gram120.checkToFrom row11663Orientation.signs (fun _ => false) box11663_3_gram119_left = true :=
  Tree.checkToFrom_close_eq box11663_3_gram120_run (by decide +kernel)

private def box11663_3_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_3_gram119_right.bind (run row11663Orientation.signs 4 0x213032b0b3a7a3b8))).map Grid.toRows)
private def box11663_3_gram121_run0 : Option (Grid 12) := box11663_3_gram121_run0Rows.map Grid.ofRows
private theorem box11663_3_gram121_run0_eq : (box11663_3_gram119_right.bind (run row11663Orientation.signs 4 0x213032b0b3a7a3b8)) = box11663_3_gram121_run0 := by decide +kernel

private theorem box11663_3_gram121_run : box11663_3_gram119_right.bind (run row11663Orientation.signs 4 0x213032b0b3a7a3b8) = box11663_3_gram121_run0 :=
  box11663_3_gram121_run0_eq

private def box11663_3_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_3_gram121_run0 0 0 3 11 (136607266774481) false).map Grid.toRows)
private def box11663_3_gram121_left : Option (Grid 12) := box11663_3_gram121_leftRows.map Grid.ofRows
private theorem box11663_3_gram121_left_eq : splitChild? row11663Orientation.signs box11663_3_gram121_run0 0 0 3 11 (136607266774481) false = box11663_3_gram121_left := by decide +kernel

private def box11663_3_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_3_gram121_run0 0 0 3 11 (136607266774481) true).map Grid.toRows)
private def box11663_3_gram121_right : Option (Grid 12) := box11663_3_gram121_rightRows.map Grid.ofRows
private theorem box11663_3_gram121_right_eq : splitChild? row11663Orientation.signs box11663_3_gram121_run0 0 0 3 11 (136607266774481) true = box11663_3_gram121_right := by decide +kernel

private def box11663_3_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_3_gram121_left.bind (run row11663Orientation.signs 14 0x832121303210218381322130321021b882b681b3b26332b0b230b130))).map Grid.toRows)
private def box11663_3_gram122_run0 : Option (Grid 12) := box11663_3_gram122_run0Rows.map Grid.ofRows
private theorem box11663_3_gram122_run0_eq : (box11663_3_gram121_left.bind (run row11663Orientation.signs 14 0x832121303210218381322130321021b882b681b3b26332b0b230b130)) = box11663_3_gram122_run0 := by decide +kernel

private theorem box11663_3_gram122_run : box11663_3_gram121_left.bind (run row11663Orientation.signs 14 0x832121303210218381322130321021b882b681b3b26332b0b230b130) = box11663_3_gram122_run0 :=
  box11663_3_gram122_run0_eq

def box11663_3_gram122 : Tree 12 := .close 14 0x832121303210218381322130321021b882b681b3b26332b0b230b130
private theorem box11663_3_gram122_checked : box11663_3_gram122.checkToFrom row11663Orientation.signs (fun _ => false) box11663_3_gram121_left = true :=
  Tree.checkToFrom_close_eq box11663_3_gram122_run (by decide +kernel)

private def box11663_3_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_3_gram121_right.bind (run row11663Orientation.signs 1 0xb083))).map Grid.toRows)
private def box11663_3_gram123_run0 : Option (Grid 12) := box11663_3_gram123_run0Rows.map Grid.ofRows
private theorem box11663_3_gram123_run0_eq : (box11663_3_gram121_right.bind (run row11663Orientation.signs 1 0xb083)) = box11663_3_gram123_run0 := by decide +kernel

private theorem box11663_3_gram123_run : box11663_3_gram121_right.bind (run row11663Orientation.signs 1 0xb083) = box11663_3_gram123_run0 :=
  box11663_3_gram123_run0_eq

def box11663_3_gram123 : Tree 12 := .close 1 0xb083
private theorem box11663_3_gram123_checked : box11663_3_gram123.checkToFrom row11663Orientation.signs (fun _ => false) box11663_3_gram121_right = true :=
  Tree.checkToFrom_close_eq box11663_3_gram123_run (by decide +kernel)

def box11663_3_gram121 : Tree 12 := .split 4 0x213032b0b3a7a3b8 3 11 (136607266774481) box11663_3_gram122 box11663_3_gram123
private theorem box11663_3_gram121_checked : box11663_3_gram121.checkToFrom row11663Orientation.signs (fun _ => false) box11663_3_gram119_right = true :=
  Tree.checkToFrom_split_eq box11663_3_gram121_run box11663_3_gram121_left_eq box11663_3_gram121_right_eq box11663_3_gram122_checked box11663_3_gram123_checked

def box11663_3_gram119 : Tree 12 := .split 0 0x0 8 11 (-101211889490419) box11663_3_gram120 box11663_3_gram121
private theorem box11663_3_gram119_checked : box11663_3_gram119.checkToFrom row11663Orientation.signs (fun _ => false) box11663_3_gram111_right = true :=
  Tree.checkToFrom_split_eq box11663_3_gram119_run box11663_3_gram119_left_eq box11663_3_gram119_right_eq box11663_3_gram120_checked box11663_3_gram121_checked

def box11663_3_gram111 : Tree 12 := .split 1 0x82b6 0 11 (166939691637968) box11663_3_gram112 box11663_3_gram119
private theorem box11663_3_gram111_checked : box11663_3_gram111.checkToFrom row11663Orientation.signs (fun _ => false) box11663_3_gram110_left = true :=
  Tree.checkToFrom_split_eq box11663_3_gram111_run box11663_3_gram111_left_eq box11663_3_gram111_right_eq box11663_3_gram112_checked box11663_3_gram119_checked

private theorem box11663_3_gram124_run : box11663_3_gram110_right.bind (run row11663Orientation.signs 0 0x0) = box11663_3_gram110_right :=
  run_from_zero row11663Orientation.signs 0 box11663_3_gram110_right

private def box11663_3_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_3_gram110_right 0 0 3 11 (158156286363844) false).map Grid.toRows)
private def box11663_3_gram124_left : Option (Grid 12) := box11663_3_gram124_leftRows.map Grid.ofRows
private theorem box11663_3_gram124_left_eq : splitChild? row11663Orientation.signs box11663_3_gram110_right 0 0 3 11 (158156286363844) false = box11663_3_gram124_left := by decide +kernel

private def box11663_3_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_3_gram110_right 0 0 3 11 (158156286363844) true).map Grid.toRows)
private def box11663_3_gram124_right : Option (Grid 12) := box11663_3_gram124_rightRows.map Grid.ofRows
private theorem box11663_3_gram124_right_eq : splitChild? row11663Orientation.signs box11663_3_gram110_right 0 0 3 11 (158156286363844) true = box11663_3_gram124_right := by decide +kernel

private theorem box11663_3_gram125_run : box11663_3_gram124_left.bind (run row11663Orientation.signs 0 0x0) = box11663_3_gram124_left :=
  run_from_zero row11663Orientation.signs 0 box11663_3_gram124_left

private def box11663_3_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_3_gram124_left 0 0 0 11 (166939691637968) false).map Grid.toRows)
private def box11663_3_gram125_left : Option (Grid 12) := box11663_3_gram125_leftRows.map Grid.ofRows
private theorem box11663_3_gram125_left_eq : splitChild? row11663Orientation.signs box11663_3_gram124_left 0 0 0 11 (166939691637968) false = box11663_3_gram125_left := by decide +kernel

private def box11663_3_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_3_gram124_left 0 0 0 11 (166939691637968) true).map Grid.toRows)
private def box11663_3_gram125_right : Option (Grid 12) := box11663_3_gram125_rightRows.map Grid.ofRows
private theorem box11663_3_gram125_right_eq : splitChild? row11663Orientation.signs box11663_3_gram124_left 0 0 0 11 (166939691637968) true = box11663_3_gram125_right := by decide +kernel

private theorem box11663_3_gram126_run : box11663_3_gram125_left.bind (run row11663Orientation.signs 0 0x0) = box11663_3_gram125_left :=
  run_from_zero row11663Orientation.signs 0 box11663_3_gram125_left

private def box11663_3_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_3_gram125_left 0 0 8 11 (-51009445525529) false).map Grid.toRows)
private def box11663_3_gram126_left : Option (Grid 12) := box11663_3_gram126_leftRows.map Grid.ofRows
private theorem box11663_3_gram126_left_eq : splitChild? row11663Orientation.signs box11663_3_gram125_left 0 0 8 11 (-51009445525529) false = box11663_3_gram126_left := by decide +kernel

private def box11663_3_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_3_gram125_left 0 0 8 11 (-51009445525529) true).map Grid.toRows)
private def box11663_3_gram126_right : Option (Grid 12) := box11663_3_gram126_rightRows.map Grid.ofRows
private theorem box11663_3_gram126_right_eq : splitChild? row11663Orientation.signs box11663_3_gram125_left 0 0 8 11 (-51009445525529) true = box11663_3_gram126_right := by decide +kernel

private def box11663_3_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_3_gram126_left.bind (run row11663Orientation.signs 4 0x64b996b893b882b6))).map Grid.toRows)
private def box11663_3_gram127_run0 : Option (Grid 12) := box11663_3_gram127_run0Rows.map Grid.ofRows
private theorem box11663_3_gram127_run0_eq : (box11663_3_gram126_left.bind (run row11663Orientation.signs 4 0x64b996b893b882b6)) = box11663_3_gram127_run0 := by decide +kernel

private theorem box11663_3_gram127_run : box11663_3_gram126_left.bind (run row11663Orientation.signs 4 0x64b996b893b882b6) = box11663_3_gram127_run0 :=
  box11663_3_gram127_run0_eq

private def box11663_3_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_3_gram127_run0 0 0 3 11 (134601616162643) false).map Grid.toRows)
private def box11663_3_gram127_left : Option (Grid 12) := box11663_3_gram127_leftRows.map Grid.ofRows
private theorem box11663_3_gram127_left_eq : splitChild? row11663Orientation.signs box11663_3_gram127_run0 0 0 3 11 (134601616162643) false = box11663_3_gram127_left := by decide +kernel

private def box11663_3_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_3_gram127_run0 0 0 3 11 (134601616162643) true).map Grid.toRows)
private def box11663_3_gram127_right : Option (Grid 12) := box11663_3_gram127_rightRows.map Grid.ofRows
private theorem box11663_3_gram127_right_eq : splitChild? row11663Orientation.signs box11663_3_gram127_run0 0 0 3 11 (134601616162643) true = box11663_3_gram127_right := by decide +kernel

private def box11663_3_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_3_gram127_left.bind (run row11663Orientation.signs 32 0x90b8609892b690b680b6b263603232b090b8609890b680b6b263603232b0609890b6b26332b0609890b6b26332b0609890b6b263603232b0b26332b090b876b3b26332b0))).map Grid.toRows)
private def box11663_3_gram128_run0 : Option (Grid 12) := box11663_3_gram128_run0Rows.map Grid.ofRows
private theorem box11663_3_gram128_run0_eq : (box11663_3_gram127_left.bind (run row11663Orientation.signs 32 0x90b8609892b690b680b6b263603232b090b8609890b680b6b263603232b0609890b6b26332b0609890b6b26332b0609890b6b263603232b0b26332b090b876b3b26332b0)) = box11663_3_gram128_run0 := by decide +kernel

private def box11663_3_gram128_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_3_gram128_run0.bind (run row11663Orientation.signs 2 0x90b86098))).map Grid.toRows)
private def box11663_3_gram128_run32 : Option (Grid 12) := box11663_3_gram128_run32Rows.map Grid.ofRows
private theorem box11663_3_gram128_run32_eq : (box11663_3_gram128_run0.bind (run row11663Orientation.signs 2 0x90b86098)) = box11663_3_gram128_run32 := by decide +kernel

private theorem box11663_3_gram128_run : box11663_3_gram127_left.bind (run row11663Orientation.signs 34 0x90b8609892b690b680b6b263603232b090b8609890b680b6b263603232b0609890b6b26332b0609890b6b26332b0609890b6b263603232b0b26332b090b876b3b26332b0) = box11663_3_gram128_run32 :=
  run_from_eq row11663Orientation.signs 32 2 0x90b8609892b690b680b6b263603232b090b8609890b680b6b263603232b0609890b6b26332b0609890b6b26332b0609890b6b263603232b0b26332b090b876b3b26332b0 box11663_3_gram128_run0_eq (box11663_3_gram128_run32_eq)

private def box11663_3_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_3_gram128_run32 0 0 0 11 (147776724073830) false).map Grid.toRows)
private def box11663_3_gram128_left : Option (Grid 12) := box11663_3_gram128_leftRows.map Grid.ofRows
private theorem box11663_3_gram128_left_eq : splitChild? row11663Orientation.signs box11663_3_gram128_run32 0 0 0 11 (147776724073830) false = box11663_3_gram128_left := by decide +kernel

private def box11663_3_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_3_gram128_run32 0 0 0 11 (147776724073830) true).map Grid.toRows)
private def box11663_3_gram128_right : Option (Grid 12) := box11663_3_gram128_rightRows.map Grid.ofRows
private theorem box11663_3_gram128_right_eq : splitChild? row11663Orientation.signs box11663_3_gram128_run32 0 0 0 11 (147776724073830) true = box11663_3_gram128_right := by decide +kernel

private def box11663_3_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_3_gram128_left.bind (run row11663Orientation.signs 32 0x6432432132b0b260609842a5a2546493a2934293a392a4524361904140319321a49093804310619890b642a5a29342934093a07392632163a392a0926432913243614031932143214021a49093808130213090b86198609890b680b642a56493a2934293a07392632163a392a092643291326132603243914031932132b0938081302130a0b890b86198609890b680b6b286928642a5a2939263a392913260324391932182b032b093809130213090b8609890b680b6b286928681b370b3603282b032b0b1306130))).map Grid.toRows)
private def box11663_3_gram129_run0 : Option (Grid 12) := box11663_3_gram129_run0Rows.map Grid.ofRows
private theorem box11663_3_gram129_run0_eq : (box11663_3_gram128_left.bind (run row11663Orientation.signs 32 0x6432432132b0b260609842a5a2546493a2934293a392a4524361904140319321a49093804310619890b642a5a29342934093a07392632163a392a0926432913243614031932143214021a49093808130213090b86198609890b680b642a56493a2934293a07392632163a392a092643291326132603243914031932132b0938081302130a0b890b86198609890b680b6b286928642a5a2939263a392913260324391932182b032b093809130213090b8609890b680b6b286928681b370b3603282b032b0b1306130)) = box11663_3_gram129_run0 := by decide +kernel

private def box11663_3_gram129_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_3_gram129_run0.bind (run row11663Orientation.signs 32 0x6432432132b0b260609842a5a2546493a2934293a392a4524361904140319321a49093804310619890b642a5a29342934093a07392632163a392a0926432913243614031932143214021a49093808130213090b86198609890b680b642a56493a2934293a07392632163a392a092643291326132603243914031932132b0938081302130a0b890b8))).map Grid.toRows)
private def box11663_3_gram129_run32 : Option (Grid 12) := box11663_3_gram129_run32Rows.map Grid.ofRows
private theorem box11663_3_gram129_run32_eq : (box11663_3_gram129_run0.bind (run row11663Orientation.signs 32 0x6432432132b0b260609842a5a2546493a2934293a392a4524361904140319321a49093804310619890b642a5a29342934093a07392632163a392a0926432913243614031932143214021a49093808130213090b86198609890b680b642a56493a2934293a07392632163a392a092643291326132603243914031932132b0938081302130a0b890b8)) = box11663_3_gram129_run32 := by decide +kernel

private def box11663_3_gram129_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_3_gram129_run32.bind (run row11663Orientation.signs 32 0x6432432132b0b260609842a5a2546493a2934293a392a4524361904140319321a49093804310619890b642a5a29342934093a07392632163a392a092643291324361403193214321))).map Grid.toRows)
private def box11663_3_gram129_run64 : Option (Grid 12) := box11663_3_gram129_run64Rows.map Grid.ofRows
private theorem box11663_3_gram129_run64_eq : (box11663_3_gram129_run32.bind (run row11663Orientation.signs 32 0x6432432132b0b260609842a5a2546493a2934293a392a4524361904140319321a49093804310619890b642a5a29342934093a07392632163a392a092643291324361403193214321)) = box11663_3_gram129_run64 := by decide +kernel

private def box11663_3_gram129_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_3_gram129_run64.bind (run row11663Orientation.signs 4 0x6432432132b0b260))).map Grid.toRows)
private def box11663_3_gram129_run96 : Option (Grid 12) := box11663_3_gram129_run96Rows.map Grid.ofRows
private theorem box11663_3_gram129_run96_eq : (box11663_3_gram129_run64.bind (run row11663Orientation.signs 4 0x6432432132b0b260)) = box11663_3_gram129_run96 := by decide +kernel

private theorem box11663_3_gram129_run : box11663_3_gram128_left.bind (run row11663Orientation.signs 100 0x6432432132b0b260609842a5a2546493a2934293a392a4524361904140319321a49093804310619890b642a5a29342934093a07392632163a392a0926432913243614031932143214021a49093808130213090b86198609890b680b642a56493a2934293a07392632163a392a092643291326132603243914031932132b0938081302130a0b890b86198609890b680b6b286928642a5a2939263a392913260324391932182b032b093809130213090b8609890b680b6b286928681b370b3603282b032b0b1306130) = box11663_3_gram129_run96 :=
  run_from_eq row11663Orientation.signs 32 68 0x6432432132b0b260609842a5a2546493a2934293a392a4524361904140319321a49093804310619890b642a5a29342934093a07392632163a392a0926432913243614031932143214021a49093808130213090b86198609890b680b642a56493a2934293a07392632163a392a092643291326132603243914031932132b0938081302130a0b890b86198609890b680b6b286928642a5a2939263a392913260324391932182b032b093809130213090b8609890b680b6b286928681b370b3603282b032b0b1306130 box11663_3_gram129_run0_eq (run_from_eq row11663Orientation.signs 32 36 0x6432432132b0b260609842a5a2546493a2934293a392a4524361904140319321a49093804310619890b642a5a29342934093a07392632163a392a0926432913243614031932143214021a49093808130213090b86198609890b680b642a56493a2934293a07392632163a392a092643291326132603243914031932132b0938081302130a0b890b8 box11663_3_gram129_run32_eq (run_from_eq row11663Orientation.signs 32 4 0x6432432132b0b260609842a5a2546493a2934293a392a4524361904140319321a49093804310619890b642a5a29342934093a07392632163a392a092643291324361403193214321 box11663_3_gram129_run64_eq (box11663_3_gram129_run96_eq)))

def box11663_3_gram129 : Tree 12 := .close 100 0x6432432132b0b260609842a5a2546493a2934293a392a4524361904140319321a49093804310619890b642a5a29342934093a07392632163a392a0926432913243614031932143214021a49093808130213090b86198609890b680b642a56493a2934293a07392632163a392a092643291326132603243914031932132b0938081302130a0b890b86198609890b680b6b286928642a5a2939263a392913260324391932182b032b093809130213090b8609890b680b6b286928681b370b3603282b032b0b1306130
private theorem box11663_3_gram129_checked : box11663_3_gram129.checkToFrom row11663Orientation.signs (fun _ => false) box11663_3_gram128_left = true :=
  Tree.checkToFrom_close_eq box11663_3_gram129_run (by decide +kernel)

private def box11663_3_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_3_gram128_right.bind (run row11663Orientation.signs 32 0x10434392435253a792b642a5a493a29342934093b263a392403175219321432132b09380213092b680b6908642a5519472b3a29342932183b263a392913260324391932132b0213021b890b860b892b682b672b680b681b3b26372639132603232b0b230b1302130))).map Grid.toRows)
private def box11663_3_gram130_run0 : Option (Grid 12) := box11663_3_gram130_run0Rows.map Grid.ofRows
private theorem box11663_3_gram130_run0_eq : (box11663_3_gram128_right.bind (run row11663Orientation.signs 32 0x10434392435253a792b642a5a493a29342934093b263a392403175219321432132b09380213092b680b6908642a5519472b3a29342932183b263a392913260324391932132b0213021b890b860b892b682b672b680b681b3b26372639132603232b0b230b1302130)) = box11663_3_gram130_run0 := by decide +kernel

private def box11663_3_gram130_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_3_gram130_run0.bind (run row11663Orientation.signs 20 0x10434392435253a792b642a5a493a29342934093b263a392403175219321432132b09380213092b6))).map Grid.toRows)
private def box11663_3_gram130_run32 : Option (Grid 12) := box11663_3_gram130_run32Rows.map Grid.ofRows
private theorem box11663_3_gram130_run32_eq : (box11663_3_gram130_run0.bind (run row11663Orientation.signs 20 0x10434392435253a792b642a5a493a29342934093b263a392403175219321432132b09380213092b6)) = box11663_3_gram130_run32 := by decide +kernel

private theorem box11663_3_gram130_run : box11663_3_gram128_right.bind (run row11663Orientation.signs 52 0x10434392435253a792b642a5a493a29342934093b263a392403175219321432132b09380213092b680b6908642a5519472b3a29342932183b263a392913260324391932132b0213021b890b860b892b682b672b680b681b3b26372639132603232b0b230b1302130) = box11663_3_gram130_run32 :=
  run_from_eq row11663Orientation.signs 32 20 0x10434392435253a792b642a5a493a29342934093b263a392403175219321432132b09380213092b680b6908642a5519472b3a29342932183b263a392913260324391932132b0213021b890b860b892b682b672b680b681b3b26372639132603232b0b230b1302130 box11663_3_gram130_run0_eq (box11663_3_gram130_run32_eq)

def box11663_3_gram130 : Tree 12 := .close 52 0x10434392435253a792b642a5a493a29342934093b263a392403175219321432132b09380213092b680b6908642a5519472b3a29342932183b263a392913260324391932132b0213021b890b860b892b682b672b680b681b3b26372639132603232b0b230b1302130
private theorem box11663_3_gram130_checked : box11663_3_gram130.checkToFrom row11663Orientation.signs (fun _ => false) box11663_3_gram128_right = true :=
  Tree.checkToFrom_close_eq box11663_3_gram130_run (by decide +kernel)

def box11663_3_gram128 : Tree 12 := .split 34 0x90b8609892b690b680b6b263603232b090b8609890b680b6b263603232b0609890b6b26332b0609890b6b26332b0609890b6b263603232b0b26332b090b876b3b26332b0 0 11 (147776724073830) box11663_3_gram129 box11663_3_gram130
private theorem box11663_3_gram128_checked : box11663_3_gram128.checkToFrom row11663Orientation.signs (fun _ => false) box11663_3_gram127_left = true :=
  Tree.checkToFrom_split_eq box11663_3_gram128_run box11663_3_gram128_left_eq box11663_3_gram128_right_eq box11663_3_gram129_checked box11663_3_gram130_checked

private def box11663_3_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_3_gram127_right.bind (run row11663Orientation.signs 1 0x63b7))).map Grid.toRows)
private def box11663_3_gram131_run0 : Option (Grid 12) := box11663_3_gram131_run0Rows.map Grid.ofRows
private theorem box11663_3_gram131_run0_eq : (box11663_3_gram127_right.bind (run row11663Orientation.signs 1 0x63b7)) = box11663_3_gram131_run0 := by decide +kernel

private theorem box11663_3_gram131_run : box11663_3_gram127_right.bind (run row11663Orientation.signs 1 0x63b7) = box11663_3_gram131_run0 :=
  box11663_3_gram131_run0_eq

def box11663_3_gram131 : Tree 12 := .close 1 0x63b7
private theorem box11663_3_gram131_checked : box11663_3_gram131.checkToFrom row11663Orientation.signs (fun _ => false) box11663_3_gram127_right = true :=
  Tree.checkToFrom_close_eq box11663_3_gram131_run (by decide +kernel)

def box11663_3_gram127 : Tree 12 := .split 4 0x64b996b893b882b6 3 11 (134601616162643) box11663_3_gram128 box11663_3_gram131
private theorem box11663_3_gram127_checked : box11663_3_gram127.checkToFrom row11663Orientation.signs (fun _ => false) box11663_3_gram126_left = true :=
  Tree.checkToFrom_split_eq box11663_3_gram127_run box11663_3_gram127_left_eq box11663_3_gram127_right_eq box11663_3_gram128_checked box11663_3_gram131_checked

private def box11663_3_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_3_gram126_right.bind (run row11663Orientation.signs 1 0xb986))).map Grid.toRows)
private def box11663_3_gram132_run0 : Option (Grid 12) := box11663_3_gram132_run0Rows.map Grid.ofRows
private theorem box11663_3_gram132_run0_eq : (box11663_3_gram126_right.bind (run row11663Orientation.signs 1 0xb986)) = box11663_3_gram132_run0 := by decide +kernel

private theorem box11663_3_gram132_run : box11663_3_gram126_right.bind (run row11663Orientation.signs 1 0xb986) = box11663_3_gram132_run0 :=
  box11663_3_gram132_run0_eq

def box11663_3_gram132 : Tree 12 := .close 1 0xb986
private theorem box11663_3_gram132_checked : box11663_3_gram132.checkToFrom row11663Orientation.signs (fun _ => false) box11663_3_gram126_right = true :=
  Tree.checkToFrom_close_eq box11663_3_gram132_run (by decide +kernel)

def box11663_3_gram126 : Tree 12 := .split 0 0x0 8 11 (-51009445525529) box11663_3_gram127 box11663_3_gram132
private theorem box11663_3_gram126_checked : box11663_3_gram126.checkToFrom row11663Orientation.signs (fun _ => false) box11663_3_gram125_left = true :=
  Tree.checkToFrom_split_eq box11663_3_gram126_run box11663_3_gram126_left_eq box11663_3_gram126_right_eq box11663_3_gram127_checked box11663_3_gram132_checked

private theorem box11663_3_gram133_run : box11663_3_gram125_right.bind (run row11663Orientation.signs 0 0x0) = box11663_3_gram125_right :=
  run_from_zero row11663Orientation.signs 0 box11663_3_gram125_right

private def box11663_3_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_3_gram125_right 0 0 8 11 (-51009445525529) false).map Grid.toRows)
private def box11663_3_gram133_left : Option (Grid 12) := box11663_3_gram133_leftRows.map Grid.ofRows
private theorem box11663_3_gram133_left_eq : splitChild? row11663Orientation.signs box11663_3_gram125_right 0 0 8 11 (-51009445525529) false = box11663_3_gram133_left := by decide +kernel

private def box11663_3_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_3_gram125_right 0 0 8 11 (-51009445525529) true).map Grid.toRows)
private def box11663_3_gram133_right : Option (Grid 12) := box11663_3_gram133_rightRows.map Grid.ofRows
private theorem box11663_3_gram133_right_eq : splitChild? row11663Orientation.signs box11663_3_gram125_right 0 0 8 11 (-51009445525529) true = box11663_3_gram133_right := by decide +kernel

private theorem box11663_3_gram134_run : box11663_3_gram133_left.bind (run row11663Orientation.signs 0 0x0) = box11663_3_gram133_left :=
  run_from_zero row11663Orientation.signs 0 box11663_3_gram133_left

private def box11663_3_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_3_gram133_left 0 0 3 11 (134601616162643) false).map Grid.toRows)
private def box11663_3_gram134_left : Option (Grid 12) := box11663_3_gram134_leftRows.map Grid.ofRows
private theorem box11663_3_gram134_left_eq : splitChild? row11663Orientation.signs box11663_3_gram133_left 0 0 3 11 (134601616162643) false = box11663_3_gram134_left := by decide +kernel

private def box11663_3_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_3_gram133_left 0 0 3 11 (134601616162643) true).map Grid.toRows)
private def box11663_3_gram134_right : Option (Grid 12) := box11663_3_gram134_rightRows.map Grid.ofRows
private theorem box11663_3_gram134_right_eq : splitChild? row11663Orientation.signs box11663_3_gram133_left 0 0 3 11 (134601616162643) true = box11663_3_gram134_right := by decide +kernel

private def box11663_3_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_3_gram134_left.bind (run row11663Orientation.signs 24 0x31828132823121303210218332102183213032102183817272b172b032b0b280213082b672b687b3b26332b0b230b130))).map Grid.toRows)
private def box11663_3_gram135_run0 : Option (Grid 12) := box11663_3_gram135_run0Rows.map Grid.ofRows
private theorem box11663_3_gram135_run0_eq : (box11663_3_gram134_left.bind (run row11663Orientation.signs 24 0x31828132823121303210218332102183213032102183817272b172b032b0b280213082b672b687b3b26332b0b230b130)) = box11663_3_gram135_run0 := by decide +kernel

private theorem box11663_3_gram135_run : box11663_3_gram134_left.bind (run row11663Orientation.signs 24 0x31828132823121303210218332102183213032102183817272b172b032b0b280213082b672b687b3b26332b0b230b130) = box11663_3_gram135_run0 :=
  box11663_3_gram135_run0_eq

def box11663_3_gram135 : Tree 12 := .close 24 0x31828132823121303210218332102183213032102183817272b172b032b0b280213082b672b687b3b26332b0b230b130
private theorem box11663_3_gram135_checked : box11663_3_gram135.checkToFrom row11663Orientation.signs (fun _ => false) box11663_3_gram134_left = true :=
  Tree.checkToFrom_close_eq box11663_3_gram135_run (by decide +kernel)

private def box11663_3_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_3_gram134_right.bind (run row11663Orientation.signs 1 0x63b7))).map Grid.toRows)
private def box11663_3_gram136_run0 : Option (Grid 12) := box11663_3_gram136_run0Rows.map Grid.ofRows
private theorem box11663_3_gram136_run0_eq : (box11663_3_gram134_right.bind (run row11663Orientation.signs 1 0x63b7)) = box11663_3_gram136_run0 := by decide +kernel

private theorem box11663_3_gram136_run : box11663_3_gram134_right.bind (run row11663Orientation.signs 1 0x63b7) = box11663_3_gram136_run0 :=
  box11663_3_gram136_run0_eq

def box11663_3_gram136 : Tree 12 := .close 1 0x63b7
private theorem box11663_3_gram136_checked : box11663_3_gram136.checkToFrom row11663Orientation.signs (fun _ => false) box11663_3_gram134_right = true :=
  Tree.checkToFrom_close_eq box11663_3_gram136_run (by decide +kernel)

def box11663_3_gram134 : Tree 12 := .split 0 0x0 3 11 (134601616162643) box11663_3_gram135 box11663_3_gram136
private theorem box11663_3_gram134_checked : box11663_3_gram134.checkToFrom row11663Orientation.signs (fun _ => false) box11663_3_gram133_left = true :=
  Tree.checkToFrom_split_eq box11663_3_gram134_run box11663_3_gram134_left_eq box11663_3_gram134_right_eq box11663_3_gram135_checked box11663_3_gram136_checked

private def box11663_3_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_3_gram133_right.bind (run row11663Orientation.signs 1 0xb986))).map Grid.toRows)
private def box11663_3_gram137_run0 : Option (Grid 12) := box11663_3_gram137_run0Rows.map Grid.ofRows
private theorem box11663_3_gram137_run0_eq : (box11663_3_gram133_right.bind (run row11663Orientation.signs 1 0xb986)) = box11663_3_gram137_run0 := by decide +kernel

private theorem box11663_3_gram137_run : box11663_3_gram133_right.bind (run row11663Orientation.signs 1 0xb986) = box11663_3_gram137_run0 :=
  box11663_3_gram137_run0_eq

def box11663_3_gram137 : Tree 12 := .close 1 0xb986
private theorem box11663_3_gram137_checked : box11663_3_gram137.checkToFrom row11663Orientation.signs (fun _ => false) box11663_3_gram133_right = true :=
  Tree.checkToFrom_close_eq box11663_3_gram137_run (by decide +kernel)

def box11663_3_gram133 : Tree 12 := .split 0 0x0 8 11 (-51009445525529) box11663_3_gram134 box11663_3_gram137
private theorem box11663_3_gram133_checked : box11663_3_gram133.checkToFrom row11663Orientation.signs (fun _ => false) box11663_3_gram125_right = true :=
  Tree.checkToFrom_split_eq box11663_3_gram133_run box11663_3_gram133_left_eq box11663_3_gram133_right_eq box11663_3_gram134_checked box11663_3_gram137_checked

def box11663_3_gram125 : Tree 12 := .split 0 0x0 0 11 (166939691637968) box11663_3_gram126 box11663_3_gram133
private theorem box11663_3_gram125_checked : box11663_3_gram125.checkToFrom row11663Orientation.signs (fun _ => false) box11663_3_gram124_left = true :=
  Tree.checkToFrom_split_eq box11663_3_gram125_run box11663_3_gram125_left_eq box11663_3_gram125_right_eq box11663_3_gram126_checked box11663_3_gram133_checked

private def box11663_3_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_3_gram124_right.bind (run row11663Orientation.signs 1 0x63b7))).map Grid.toRows)
private def box11663_3_gram138_run0 : Option (Grid 12) := box11663_3_gram138_run0Rows.map Grid.ofRows
private theorem box11663_3_gram138_run0_eq : (box11663_3_gram124_right.bind (run row11663Orientation.signs 1 0x63b7)) = box11663_3_gram138_run0 := by decide +kernel

private theorem box11663_3_gram138_run : box11663_3_gram124_right.bind (run row11663Orientation.signs 1 0x63b7) = box11663_3_gram138_run0 :=
  box11663_3_gram138_run0_eq

def box11663_3_gram138 : Tree 12 := .close 1 0x63b7
private theorem box11663_3_gram138_checked : box11663_3_gram138.checkToFrom row11663Orientation.signs (fun _ => false) box11663_3_gram124_right = true :=
  Tree.checkToFrom_close_eq box11663_3_gram138_run (by decide +kernel)

def box11663_3_gram124 : Tree 12 := .split 0 0x0 3 11 (158156286363844) box11663_3_gram125 box11663_3_gram138
private theorem box11663_3_gram124_checked : box11663_3_gram124.checkToFrom row11663Orientation.signs (fun _ => false) box11663_3_gram110_right = true :=
  Tree.checkToFrom_split_eq box11663_3_gram124_run box11663_3_gram124_left_eq box11663_3_gram124_right_eq box11663_3_gram125_checked box11663_3_gram138_checked

def box11663_3_gram110 : Tree 12 := .split 0 0x0 8 11 (-74632971071320) box11663_3_gram111 box11663_3_gram124
private theorem box11663_3_gram110_checked : box11663_3_gram110.checkToFrom row11663Orientation.signs (fun _ => false) box11663_3_gram100_right = true :=
  Tree.checkToFrom_split_eq box11663_3_gram110_run box11663_3_gram110_left_eq box11663_3_gram110_right_eq box11663_3_gram111_checked box11663_3_gram124_checked

def box11663_3_gram100 : Tree 12 := .split 5 0x908393b6a3b763b7b263 0 11 (128613756509692) box11663_3_gram101 box11663_3_gram110
theorem box11663_3_gram100_checked : box11663_3_gram100.checkToFrom row11663Orientation.signs (fun _ => false) box11663_3_gram32_right = true :=
  Tree.checkToFrom_split_eq box11663_3_gram100_run box11663_3_gram100_left_eq box11663_3_gram100_right_eq box11663_3_gram101_checked box11663_3_gram110_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
