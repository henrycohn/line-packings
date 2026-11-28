module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box00.Bounds

/-! # Gram checks for row 11663 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11663_0_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_0_gram28_right.bind (run row11663Orientation.signs 3 0xa3b763b7b263))).map Grid.toRows)
private def box11663_0_gram86_run0 : Option (Grid 12) := box11663_0_gram86_run0Rows.map Grid.ofRows
private theorem box11663_0_gram86_run0_eq : (box11663_0_gram28_right.bind (run row11663Orientation.signs 3 0xa3b763b7b263)) = box11663_0_gram86_run0 := by decide +kernel

private theorem box11663_0_gram86_run : box11663_0_gram28_right.bind (run row11663Orientation.signs 3 0xa3b763b7b263) = box11663_0_gram86_run0 :=
  box11663_0_gram86_run0_eq

private def box11663_0_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_0_gram86_run0 0 0 0 11 (125473212053848) false).map Grid.toRows)
private def box11663_0_gram86_left : Option (Grid 12) := box11663_0_gram86_leftRows.map Grid.ofRows
private theorem box11663_0_gram86_left_eq : splitChild? row11663Orientation.signs box11663_0_gram86_run0 0 0 0 11 (125473212053848) false = box11663_0_gram86_left := by decide +kernel

private def box11663_0_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_0_gram86_run0 0 0 0 11 (125473212053848) true).map Grid.toRows)
private def box11663_0_gram86_right : Option (Grid 12) := box11663_0_gram86_rightRows.map Grid.ofRows
private theorem box11663_0_gram86_right_eq : splitChild? row11663Orientation.signs box11663_0_gram86_run0 0 0 0 11 (125473212053848) true = box11663_0_gram86_right := by decide +kernel

private def box11663_0_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_0_gram86_left.bind (run row11663Orientation.signs 1 0xb830))).map Grid.toRows)
private def box11663_0_gram87_run0 : Option (Grid 12) := box11663_0_gram87_run0Rows.map Grid.ofRows
private theorem box11663_0_gram87_run0_eq : (box11663_0_gram86_left.bind (run row11663Orientation.signs 1 0xb830)) = box11663_0_gram87_run0 := by decide +kernel

private theorem box11663_0_gram87_run : box11663_0_gram86_left.bind (run row11663Orientation.signs 1 0xb830) = box11663_0_gram87_run0 :=
  box11663_0_gram87_run0_eq

private def box11663_0_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_0_gram87_run0 0 0 8 11 (-64090866960450) false).map Grid.toRows)
private def box11663_0_gram87_left : Option (Grid 12) := box11663_0_gram87_leftRows.map Grid.ofRows
private theorem box11663_0_gram87_left_eq : splitChild? row11663Orientation.signs box11663_0_gram87_run0 0 0 8 11 (-64090866960450) false = box11663_0_gram87_left := by decide +kernel

private def box11663_0_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_0_gram87_run0 0 0 8 11 (-64090866960450) true).map Grid.toRows)
private def box11663_0_gram87_right : Option (Grid 12) := box11663_0_gram87_rightRows.map Grid.ofRows
private theorem box11663_0_gram87_right_eq : splitChild? row11663Orientation.signs box11663_0_gram87_run0 0 0 8 11 (-64090866960450) true = box11663_0_gram87_right := by decide +kernel

private def box11663_0_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_0_gram87_left.bind (run row11663Orientation.signs 10 0x90b6a183817096b8a3b882b687b370b3b083b380))).map Grid.toRows)
private def box11663_0_gram88_run0 : Option (Grid 12) := box11663_0_gram88_run0Rows.map Grid.ofRows
private theorem box11663_0_gram88_run0_eq : (box11663_0_gram87_left.bind (run row11663Orientation.signs 10 0x90b6a183817096b8a3b882b687b370b3b083b380)) = box11663_0_gram88_run0 := by decide +kernel

private theorem box11663_0_gram88_run : box11663_0_gram87_left.bind (run row11663Orientation.signs 10 0x90b6a183817096b8a3b882b687b370b3b083b380) = box11663_0_gram88_run0 :=
  box11663_0_gram88_run0_eq

private def box11663_0_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_0_gram88_run0 0 0 3 11 (133263704977597) false).map Grid.toRows)
private def box11663_0_gram88_left : Option (Grid 12) := box11663_0_gram88_leftRows.map Grid.ofRows
private theorem box11663_0_gram88_left_eq : splitChild? row11663Orientation.signs box11663_0_gram88_run0 0 0 3 11 (133263704977597) false = box11663_0_gram88_left := by decide +kernel

private def box11663_0_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_0_gram88_run0 0 0 3 11 (133263704977597) true).map Grid.toRows)
private def box11663_0_gram88_right : Option (Grid 12) := box11663_0_gram88_rightRows.map Grid.ofRows
private theorem box11663_0_gram88_right_eq : splitChild? row11663Orientation.signs box11663_0_gram88_run0 0 0 3 11 (133263704977597) true = box11663_0_gram88_right := by decide +kernel

private def box11663_0_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_0_gram88_left.bind (run row11663Orientation.signs 32 0x91b6b28682b0617075a9b286976360326071932182b032b0213091b6b2869286216382b032b0b28682b0617096b893b8b28682b0b830b28671838073603282b0b26032606071b830873061987183708380737263603261703260873091ba87b376b381b361b370b3ba73b130))).map Grid.toRows)
private def box11663_0_gram89_run0 : Option (Grid 12) := box11663_0_gram89_run0Rows.map Grid.ofRows
private theorem box11663_0_gram89_run0_eq : (box11663_0_gram88_left.bind (run row11663Orientation.signs 32 0x91b6b28682b0617075a9b286976360326071932182b032b0213091b6b2869286216382b032b0b28682b0617096b893b8b28682b0b830b28671838073603282b0b26032606071b830873061987183708380737263603261703260873091ba87b376b381b361b370b3ba73b130)) = box11663_0_gram89_run0 := by decide +kernel

private def box11663_0_gram89_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_0_gram89_run0.bind (run row11663Orientation.signs 22 0x91b6b28682b0617075a9b286976360326071932182b032b0213091b6b2869286216382b032b0b28682b06170))).map Grid.toRows)
private def box11663_0_gram89_run32 : Option (Grid 12) := box11663_0_gram89_run32Rows.map Grid.ofRows
private theorem box11663_0_gram89_run32_eq : (box11663_0_gram89_run0.bind (run row11663Orientation.signs 22 0x91b6b28682b0617075a9b286976360326071932182b032b0213091b6b2869286216382b032b0b28682b06170)) = box11663_0_gram89_run32 := by decide +kernel

private theorem box11663_0_gram89_run : box11663_0_gram88_left.bind (run row11663Orientation.signs 54 0x91b6b28682b0617075a9b286976360326071932182b032b0213091b6b2869286216382b032b0b28682b0617096b893b8b28682b0b830b28671838073603282b0b26032606071b830873061987183708380737263603261703260873091ba87b376b381b361b370b3ba73b130) = box11663_0_gram89_run32 :=
  run_from_eq row11663Orientation.signs 32 22 0x91b6b28682b0617075a9b286976360326071932182b032b0213091b6b2869286216382b032b0b28682b0617096b893b8b28682b0b830b28671838073603282b0b26032606071b830873061987183708380737263603261703260873091ba87b376b381b361b370b3ba73b130 box11663_0_gram89_run0_eq (box11663_0_gram89_run32_eq)

private def box11663_0_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_0_gram89_run32 0 0 8 11 (-86778987347606) false).map Grid.toRows)
private def box11663_0_gram89_left : Option (Grid 12) := box11663_0_gram89_leftRows.map Grid.ofRows
private theorem box11663_0_gram89_left_eq : splitChild? row11663Orientation.signs box11663_0_gram89_run32 0 0 8 11 (-86778987347606) false = box11663_0_gram89_left := by decide +kernel

private def box11663_0_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_0_gram89_run32 0 0 8 11 (-86778987347606) true).map Grid.toRows)
private def box11663_0_gram89_right : Option (Grid 12) := box11663_0_gram89_rightRows.map Grid.ofRows
private theorem box11663_0_gram89_right_eq : splitChild? row11663Orientation.signs box11663_0_gram89_run32 0 0 8 11 (-86778987347606) true = box11663_0_gram89_right := by decide +kernel

private def box11663_0_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_0_gram89_left.bind (run row11663Orientation.signs 1 0xb083))).map Grid.toRows)
private def box11663_0_gram90_run0 : Option (Grid 12) := box11663_0_gram90_run0Rows.map Grid.ofRows
private theorem box11663_0_gram90_run0_eq : (box11663_0_gram89_left.bind (run row11663Orientation.signs 1 0xb083)) = box11663_0_gram90_run0 := by decide +kernel

private theorem box11663_0_gram90_run : box11663_0_gram89_left.bind (run row11663Orientation.signs 1 0xb083) = box11663_0_gram90_run0 :=
  box11663_0_gram90_run0_eq

def box11663_0_gram90 : Tree 12 := .close 1 0xb083
private theorem box11663_0_gram90_checked : box11663_0_gram90.checkToFrom row11663Orientation.signs (fun _ => false) box11663_0_gram89_left = true :=
  Tree.checkToFrom_close_eq box11663_0_gram90_run (by decide +kernel)

private def box11663_0_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_0_gram89_right.bind (run row11663Orientation.signs 32 0x405250314031431053a751a7a194519442934093a45295329031403175219321432132b09380213053a7b286928642a5519472b3a2934293a18321634391923190317521932182b072b032b093802130a3b892b891b890b8b286928651949083216382b032b0))).map Grid.toRows)
private def box11663_0_gram91_run0 : Option (Grid 12) := box11663_0_gram91_run0Rows.map Grid.ofRows
private theorem box11663_0_gram91_run0_eq : (box11663_0_gram89_right.bind (run row11663Orientation.signs 32 0x405250314031431053a751a7a194519442934093a45295329031403175219321432132b09380213053a7b286928642a5519472b3a2934293a18321634391923190317521932182b072b032b093802130a3b892b891b890b8b286928651949083216382b032b0)) = box11663_0_gram91_run0 := by decide +kernel

private def box11663_0_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_0_gram91_run0.bind (run row11663Orientation.signs 19 0x405250314031431053a751a7a194519442934093a45295329031403175219321432132b09380))).map Grid.toRows)
private def box11663_0_gram91_run32 : Option (Grid 12) := box11663_0_gram91_run32Rows.map Grid.ofRows
private theorem box11663_0_gram91_run32_eq : (box11663_0_gram91_run0.bind (run row11663Orientation.signs 19 0x405250314031431053a751a7a194519442934093a45295329031403175219321432132b09380)) = box11663_0_gram91_run32 := by decide +kernel

private theorem box11663_0_gram91_run : box11663_0_gram89_right.bind (run row11663Orientation.signs 51 0x405250314031431053a751a7a194519442934093a45295329031403175219321432132b09380213053a7b286928642a5519472b3a2934293a18321634391923190317521932182b072b032b093802130a3b892b891b890b8b286928651949083216382b032b0) = box11663_0_gram91_run32 :=
  run_from_eq row11663Orientation.signs 32 19 0x405250314031431053a751a7a194519442934093a45295329031403175219321432132b09380213053a7b286928642a5519472b3a2934293a18321634391923190317521932182b072b032b093802130a3b892b891b890b8b286928651949083216382b032b0 box11663_0_gram91_run0_eq (box11663_0_gram91_run32_eq)

def box11663_0_gram91 : Tree 12 := .close 51 0x405250314031431053a751a7a194519442934093a45295329031403175219321432132b09380213053a7b286928642a5519472b3a2934293a18321634391923190317521932182b072b032b093802130a3b892b891b890b8b286928651949083216382b032b0
private theorem box11663_0_gram91_checked : box11663_0_gram91.checkToFrom row11663Orientation.signs (fun _ => false) box11663_0_gram89_right = true :=
  Tree.checkToFrom_close_eq box11663_0_gram91_run (by decide +kernel)

def box11663_0_gram89 : Tree 12 := .split 54 0x91b6b28682b0617075a9b286976360326071932182b032b0213091b6b2869286216382b032b0b28682b0617096b893b8b28682b0b830b28671838073603282b0b26032606071b830873061987183708380737263603261703260873091ba87b376b381b361b370b3ba73b130 8 11 (-86778987347606) box11663_0_gram90 box11663_0_gram91
private theorem box11663_0_gram89_checked : box11663_0_gram89.checkToFrom row11663Orientation.signs (fun _ => false) box11663_0_gram88_left = true :=
  Tree.checkToFrom_split_eq box11663_0_gram89_run box11663_0_gram89_left_eq box11663_0_gram89_right_eq box11663_0_gram90_checked box11663_0_gram91_checked

private def box11663_0_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_0_gram88_right.bind (run row11663Orientation.signs 1 0xb083))).map Grid.toRows)
private def box11663_0_gram92_run0 : Option (Grid 12) := box11663_0_gram92_run0Rows.map Grid.ofRows
private theorem box11663_0_gram92_run0_eq : (box11663_0_gram88_right.bind (run row11663Orientation.signs 1 0xb083)) = box11663_0_gram92_run0 := by decide +kernel

private theorem box11663_0_gram92_run : box11663_0_gram88_right.bind (run row11663Orientation.signs 1 0xb083) = box11663_0_gram92_run0 :=
  box11663_0_gram92_run0_eq

def box11663_0_gram92 : Tree 12 := .close 1 0xb083
private theorem box11663_0_gram92_checked : box11663_0_gram92.checkToFrom row11663Orientation.signs (fun _ => false) box11663_0_gram88_right = true :=
  Tree.checkToFrom_close_eq box11663_0_gram92_run (by decide +kernel)

def box11663_0_gram88 : Tree 12 := .split 10 0x90b6a183817096b8a3b882b687b370b3b083b380 3 11 (133263704977597) box11663_0_gram89 box11663_0_gram92
private theorem box11663_0_gram88_checked : box11663_0_gram88.checkToFrom row11663Orientation.signs (fun _ => false) box11663_0_gram87_left = true :=
  Tree.checkToFrom_split_eq box11663_0_gram88_run box11663_0_gram88_left_eq box11663_0_gram88_right_eq box11663_0_gram89_checked box11663_0_gram92_checked

private def box11663_0_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_0_gram87_right.bind (run row11663Orientation.signs 22 0x96b8609890b6b896b08390836032326096b893b8609890b6b89696b8609890b6b896908396b893b8b89696b8))).map Grid.toRows)
private def box11663_0_gram93_run0 : Option (Grid 12) := box11663_0_gram93_run0Rows.map Grid.ofRows
private theorem box11663_0_gram93_run0_eq : (box11663_0_gram87_right.bind (run row11663Orientation.signs 22 0x96b8609890b6b896b08390836032326096b893b8609890b6b89696b8609890b6b896908396b893b8b89696b8)) = box11663_0_gram93_run0 := by decide +kernel

private theorem box11663_0_gram93_run : box11663_0_gram87_right.bind (run row11663Orientation.signs 22 0x96b8609890b6b896b08390836032326096b893b8609890b6b89696b8609890b6b896908396b893b8b89696b8) = box11663_0_gram93_run0 :=
  box11663_0_gram93_run0_eq

private def box11663_0_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_0_gram93_run0 0 0 0 11 (92806528755227) false).map Grid.toRows)
private def box11663_0_gram93_left : Option (Grid 12) := box11663_0_gram93_leftRows.map Grid.ofRows
private theorem box11663_0_gram93_left_eq : splitChild? row11663Orientation.signs box11663_0_gram93_run0 0 0 0 11 (92806528755227) false = box11663_0_gram93_left := by decide +kernel

private def box11663_0_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_0_gram93_run0 0 0 0 11 (92806528755227) true).map Grid.toRows)
private def box11663_0_gram93_right : Option (Grid 12) := box11663_0_gram93_rightRows.map Grid.ofRows
private theorem box11663_0_gram93_right_eq : splitChild? row11663Orientation.signs box11663_0_gram93_run0 0 0 0 11 (92806528755227) true = box11663_0_gram93_right := by decide +kernel

private def box11663_0_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_0_gram93_left.bind (run row11663Orientation.signs 32 0x9830931090b680b360329031932121b03290b3809380b1309130213093b8609890b6b286928680b3b0836032903182b032b0b38093809130609882b690b6b896b28680b3b083603282b0b380b2603260))).map Grid.toRows)
private def box11663_0_gram94_run0 : Option (Grid 12) := box11663_0_gram94_run0Rows.map Grid.ofRows
private theorem box11663_0_gram94_run0_eq : (box11663_0_gram93_left.bind (run row11663Orientation.signs 32 0x9830931090b680b360329031932121b03290b3809380b1309130213093b8609890b6b286928680b3b0836032903182b032b0b38093809130609882b690b6b896b28680b3b083603282b0b380b2603260)) = box11663_0_gram94_run0 := by decide +kernel

private def box11663_0_gram94_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_0_gram94_run0.bind (run row11663Orientation.signs 8 0x9830931090b680b360329031932121b0))).map Grid.toRows)
private def box11663_0_gram94_run32 : Option (Grid 12) := box11663_0_gram94_run32Rows.map Grid.ofRows
private theorem box11663_0_gram94_run32_eq : (box11663_0_gram94_run0.bind (run row11663Orientation.signs 8 0x9830931090b680b360329031932121b0)) = box11663_0_gram94_run32 := by decide +kernel

private theorem box11663_0_gram94_run : box11663_0_gram93_left.bind (run row11663Orientation.signs 40 0x9830931090b680b360329031932121b03290b3809380b1309130213093b8609890b6b286928680b3b0836032903182b032b0b38093809130609882b690b6b896b28680b3b083603282b0b380b2603260) = box11663_0_gram94_run32 :=
  run_from_eq row11663Orientation.signs 32 8 0x9830931090b680b360329031932121b03290b3809380b1309130213093b8609890b6b286928680b3b0836032903182b032b0b38093809130609882b690b6b896b28680b3b083603282b0b380b2603260 box11663_0_gram94_run0_eq (box11663_0_gram94_run32_eq)

def box11663_0_gram94 : Tree 12 := .close 40 0x9830931090b680b360329031932121b03290b3809380b1309130213093b8609890b6b286928680b3b0836032903182b032b0b38093809130609882b690b6b896b28680b3b083603282b0b380b2603260
private theorem box11663_0_gram94_checked : box11663_0_gram94.checkToFrom row11663Orientation.signs (fun _ => false) box11663_0_gram93_left = true :=
  Tree.checkToFrom_close_eq box11663_0_gram94_run (by decide +kernel)

private def box11663_0_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_0_gram93_right.bind (run row11663Orientation.signs 32 0x42a5a2544293932132b0a490a2909380213090b6b2869286b37642a5a293a093a392a092a06260324361903140319321402176b082b032b093809130213064b96198609890b6b2869286b37681b370b3a693a29342937063603243919031932176b082b032b0b4809380b1309130213084b9609890b6b2869286b3766132603290314031932176b082b032b0b48093806170913021306198609890b6b2869286b37670b3603243919031403176b082b032b09380913090b6b286b37670636032439176b082b032b093809130a6b893b890b860b882b690b6b896b28670b37063603282b09380b260326090b860b8b380))).map Grid.toRows)
private def box11663_0_gram95_run0 : Option (Grid 12) := box11663_0_gram95_run0Rows.map Grid.ofRows
private theorem box11663_0_gram95_run0_eq : (box11663_0_gram93_right.bind (run row11663Orientation.signs 32 0x42a5a2544293932132b0a490a2909380213090b6b2869286b37642a5a293a093a392a092a06260324361903140319321402176b082b032b093809130213064b96198609890b6b2869286b37681b370b3a693a29342937063603243919031932176b082b032b0b4809380b1309130213084b9609890b6b2869286b3766132603290314031932176b082b032b0b48093806170913021306198609890b6b2869286b37670b3603243919031403176b082b032b09380913090b6b286b37670636032439176b082b032b093809130a6b893b890b860b882b690b6b896b28670b37063603282b09380b260326090b860b8b380)) = box11663_0_gram95_run0 := by decide +kernel

private def box11663_0_gram95_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_0_gram95_run0.bind (run row11663Orientation.signs 32 0x42a5a2544293932132b0a490a2909380213090b6b2869286b37642a5a293a093a392a092a06260324361903140319321402176b082b032b093809130213064b96198609890b6b2869286b37681b370b3a693a29342937063603243919031932176b082b032b0b4809380b1309130213084b9609890b6b2869286b3766132603290314031932176b082b032b0b48093806170913021306198609890b6b2869286b37670b3603243919031403176b082b0))).map Grid.toRows)
private def box11663_0_gram95_run32 : Option (Grid 12) := box11663_0_gram95_run32Rows.map Grid.ofRows
private theorem box11663_0_gram95_run32_eq : (box11663_0_gram95_run0.bind (run row11663Orientation.signs 32 0x42a5a2544293932132b0a490a2909380213090b6b2869286b37642a5a293a093a392a092a06260324361903140319321402176b082b032b093809130213064b96198609890b6b2869286b37681b370b3a693a29342937063603243919031932176b082b032b0b4809380b1309130213084b9609890b6b2869286b3766132603290314031932176b082b032b0b48093806170913021306198609890b6b2869286b37670b3603243919031403176b082b0)) = box11663_0_gram95_run32 := by decide +kernel

private def box11663_0_gram95_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_0_gram95_run32.bind (run row11663Orientation.signs 32 0x42a5a2544293932132b0a490a2909380213090b6b2869286b37642a5a293a093a392a092a06260324361903140319321402176b082b032b093809130213064b96198609890b6b2869286b37681b370b3a693a29342937063603243919031932176b082b032b0b4809380b13091302130))).map Grid.toRows)
private def box11663_0_gram95_run64 : Option (Grid 12) := box11663_0_gram95_run64Rows.map Grid.ofRows
private theorem box11663_0_gram95_run64_eq : (box11663_0_gram95_run32.bind (run row11663Orientation.signs 32 0x42a5a2544293932132b0a490a2909380213090b6b2869286b37642a5a293a093a392a092a06260324361903140319321402176b082b032b093809130213064b96198609890b6b2869286b37681b370b3a693a29342937063603243919031932176b082b032b0b4809380b13091302130)) = box11663_0_gram95_run64 := by decide +kernel

private def box11663_0_gram95_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_0_gram95_run64.bind (run row11663Orientation.signs 24 0x42a5a2544293932132b0a490a2909380213090b6b2869286b37642a5a293a093a392a092a06260324361903140319321))).map Grid.toRows)
private def box11663_0_gram95_run96 : Option (Grid 12) := box11663_0_gram95_run96Rows.map Grid.ofRows
private theorem box11663_0_gram95_run96_eq : (box11663_0_gram95_run64.bind (run row11663Orientation.signs 24 0x42a5a2544293932132b0a490a2909380213090b6b2869286b37642a5a293a093a392a092a06260324361903140319321)) = box11663_0_gram95_run96 := by decide +kernel

private theorem box11663_0_gram95_run : box11663_0_gram93_right.bind (run row11663Orientation.signs 120 0x42a5a2544293932132b0a490a2909380213090b6b2869286b37642a5a293a093a392a092a06260324361903140319321402176b082b032b093809130213064b96198609890b6b2869286b37681b370b3a693a29342937063603243919031932176b082b032b0b4809380b1309130213084b9609890b6b2869286b3766132603290314031932176b082b032b0b48093806170913021306198609890b6b2869286b37670b3603243919031403176b082b032b09380913090b6b286b37670636032439176b082b032b093809130a6b893b890b860b882b690b6b896b28670b37063603282b09380b260326090b860b8b380) = box11663_0_gram95_run96 :=
  run_from_eq row11663Orientation.signs 32 88 0x42a5a2544293932132b0a490a2909380213090b6b2869286b37642a5a293a093a392a092a06260324361903140319321402176b082b032b093809130213064b96198609890b6b2869286b37681b370b3a693a29342937063603243919031932176b082b032b0b4809380b1309130213084b9609890b6b2869286b3766132603290314031932176b082b032b0b48093806170913021306198609890b6b2869286b37670b3603243919031403176b082b032b09380913090b6b286b37670636032439176b082b032b093809130a6b893b890b860b882b690b6b896b28670b37063603282b09380b260326090b860b8b380 box11663_0_gram95_run0_eq (run_from_eq row11663Orientation.signs 32 56 0x42a5a2544293932132b0a490a2909380213090b6b2869286b37642a5a293a093a392a092a06260324361903140319321402176b082b032b093809130213064b96198609890b6b2869286b37681b370b3a693a29342937063603243919031932176b082b032b0b4809380b1309130213084b9609890b6b2869286b3766132603290314031932176b082b032b0b48093806170913021306198609890b6b2869286b37670b3603243919031403176b082b0 box11663_0_gram95_run32_eq (run_from_eq row11663Orientation.signs 32 24 0x42a5a2544293932132b0a490a2909380213090b6b2869286b37642a5a293a093a392a092a06260324361903140319321402176b082b032b093809130213064b96198609890b6b2869286b37681b370b3a693a29342937063603243919031932176b082b032b0b4809380b13091302130 box11663_0_gram95_run64_eq (box11663_0_gram95_run96_eq)))

def box11663_0_gram95 : Tree 12 := .close 120 0x42a5a2544293932132b0a490a2909380213090b6b2869286b37642a5a293a093a392a092a06260324361903140319321402176b082b032b093809130213064b96198609890b6b2869286b37681b370b3a693a29342937063603243919031932176b082b032b0b4809380b1309130213084b9609890b6b2869286b3766132603290314031932176b082b032b0b48093806170913021306198609890b6b2869286b37670b3603243919031403176b082b032b09380913090b6b286b37670636032439176b082b032b093809130a6b893b890b860b882b690b6b896b28670b37063603282b09380b260326090b860b8b380
private theorem box11663_0_gram95_checked : box11663_0_gram95.checkToFrom row11663Orientation.signs (fun _ => false) box11663_0_gram93_right = true :=
  Tree.checkToFrom_close_eq box11663_0_gram95_run (by decide +kernel)

def box11663_0_gram93 : Tree 12 := .split 22 0x96b8609890b6b896b08390836032326096b893b8609890b6b89696b8609890b6b896908396b893b8b89696b8 0 11 (92806528755227) box11663_0_gram94 box11663_0_gram95
private theorem box11663_0_gram93_checked : box11663_0_gram93.checkToFrom row11663Orientation.signs (fun _ => false) box11663_0_gram87_right = true :=
  Tree.checkToFrom_split_eq box11663_0_gram93_run box11663_0_gram93_left_eq box11663_0_gram93_right_eq box11663_0_gram94_checked box11663_0_gram95_checked

def box11663_0_gram87 : Tree 12 := .split 1 0xb830 8 11 (-64090866960450) box11663_0_gram88 box11663_0_gram93
private theorem box11663_0_gram87_checked : box11663_0_gram87.checkToFrom row11663Orientation.signs (fun _ => false) box11663_0_gram86_left = true :=
  Tree.checkToFrom_split_eq box11663_0_gram87_run box11663_0_gram87_left_eq box11663_0_gram87_right_eq box11663_0_gram88_checked box11663_0_gram93_checked

private theorem box11663_0_gram96_run : box11663_0_gram86_right.bind (run row11663Orientation.signs 0 0x0) = box11663_0_gram86_right :=
  run_from_zero row11663Orientation.signs 0 box11663_0_gram86_right

private def box11663_0_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_0_gram86_right 0 0 8 11 (-78462449267075) false).map Grid.toRows)
private def box11663_0_gram96_left : Option (Grid 12) := box11663_0_gram96_leftRows.map Grid.ofRows
private theorem box11663_0_gram96_left_eq : splitChild? row11663Orientation.signs box11663_0_gram86_right 0 0 8 11 (-78462449267075) false = box11663_0_gram96_left := by decide +kernel

private def box11663_0_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_0_gram86_right 0 0 8 11 (-78462449267075) true).map Grid.toRows)
private def box11663_0_gram96_right : Option (Grid 12) := box11663_0_gram96_rightRows.map Grid.ofRows
private theorem box11663_0_gram96_right_eq : splitChild? row11663Orientation.signs box11663_0_gram86_right 0 0 8 11 (-78462449267075) true = box11663_0_gram96_right := by decide +kernel

private def box11663_0_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_0_gram96_left.bind (run row11663Orientation.signs 9 0x7083b3a787b376b3a3b8b3a7b863a3b882b6))).map Grid.toRows)
private def box11663_0_gram97_run0 : Option (Grid 12) := box11663_0_gram97_run0Rows.map Grid.ofRows
private theorem box11663_0_gram97_run0_eq : (box11663_0_gram96_left.bind (run row11663Orientation.signs 9 0x7083b3a787b376b3a3b8b3a7b863a3b882b6)) = box11663_0_gram97_run0 := by decide +kernel

private theorem box11663_0_gram97_run : box11663_0_gram96_left.bind (run row11663Orientation.signs 9 0x7083b3a787b376b3a3b8b3a7b863a3b882b6) = box11663_0_gram97_run0 :=
  box11663_0_gram97_run0_eq

private def box11663_0_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_0_gram97_run0 0 0 0 11 (164815265549647) false).map Grid.toRows)
private def box11663_0_gram97_left : Option (Grid 12) := box11663_0_gram97_leftRows.map Grid.ofRows
private theorem box11663_0_gram97_left_eq : splitChild? row11663Orientation.signs box11663_0_gram97_run0 0 0 0 11 (164815265549647) false = box11663_0_gram97_left := by decide +kernel

private def box11663_0_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_0_gram97_run0 0 0 0 11 (164815265549647) true).map Grid.toRows)
private def box11663_0_gram97_right : Option (Grid 12) := box11663_0_gram97_rightRows.map Grid.ofRows
private theorem box11663_0_gram97_right_eq : splitChild? row11663Orientation.signs box11663_0_gram97_run0 0 0 0 11 (164815265549647) true = box11663_0_gram97_right := by decide +kernel

private def box11663_0_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_0_gram97_left.bind (run row11663Orientation.signs 4 0x60b770b3603232b0))).map Grid.toRows)
private def box11663_0_gram98_run0 : Option (Grid 12) := box11663_0_gram98_run0Rows.map Grid.ofRows
private theorem box11663_0_gram98_run0_eq : (box11663_0_gram97_left.bind (run row11663Orientation.signs 4 0x60b770b3603232b0)) = box11663_0_gram98_run0 := by decide +kernel

private theorem box11663_0_gram98_run : box11663_0_gram97_left.bind (run row11663Orientation.signs 4 0x60b770b3603232b0) = box11663_0_gram98_run0 :=
  box11663_0_gram98_run0_eq

private def box11663_0_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_0_gram98_run0 0 0 8 11 (-108451540909718) false).map Grid.toRows)
private def box11663_0_gram98_left : Option (Grid 12) := box11663_0_gram98_leftRows.map Grid.ofRows
private theorem box11663_0_gram98_left_eq : splitChild? row11663Orientation.signs box11663_0_gram98_run0 0 0 8 11 (-108451540909718) false = box11663_0_gram98_left := by decide +kernel

private def box11663_0_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_0_gram98_run0 0 0 8 11 (-108451540909718) true).map Grid.toRows)
private def box11663_0_gram98_right : Option (Grid 12) := box11663_0_gram98_rightRows.map Grid.ofRows
private theorem box11663_0_gram98_right_eq : splitChild? row11663Orientation.signs box11663_0_gram98_run0 0 0 8 11 (-108451540909718) true = box11663_0_gram98_right := by decide +kernel

private def box11663_0_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_0_gram98_left.bind (run row11663Orientation.signs 1 0xb083))).map Grid.toRows)
private def box11663_0_gram99_run0 : Option (Grid 12) := box11663_0_gram99_run0Rows.map Grid.ofRows
private theorem box11663_0_gram99_run0_eq : (box11663_0_gram98_left.bind (run row11663Orientation.signs 1 0xb083)) = box11663_0_gram99_run0 := by decide +kernel

private theorem box11663_0_gram99_run : box11663_0_gram98_left.bind (run row11663Orientation.signs 1 0xb083) = box11663_0_gram99_run0 :=
  box11663_0_gram99_run0_eq

def box11663_0_gram99 : Tree 12 := .close 1 0xb083
private theorem box11663_0_gram99_checked : box11663_0_gram99.checkToFrom row11663Orientation.signs (fun _ => false) box11663_0_gram98_left = true :=
  Tree.checkToFrom_close_eq box11663_0_gram99_run (by decide +kernel)

private def box11663_0_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_0_gram98_right.bind (run row11663Orientation.signs 32 0x64324361642032106198609842a5a4936493a29342934093908392632163924393826432823140319321432181302130321080b6928642a54293a283926321636032a2b14391823193212130321091b8a183ba739263916321636132b1302130321061982163813061302130619880b66032b380b26032609130813090b860b890b680b66032326060b8609890b681b3b130609892b690b6908396b8a3b893b8))).map Grid.toRows)
private def box11663_0_gram100_run0 : Option (Grid 12) := box11663_0_gram100_run0Rows.map Grid.ofRows
private theorem box11663_0_gram100_run0_eq : (box11663_0_gram98_right.bind (run row11663Orientation.signs 32 0x64324361642032106198609842a5a4936493a29342934093908392632163924393826432823140319321432181302130321080b6928642a54293a283926321636032a2b14391823193212130321091b8a183ba739263916321636132b1302130321061982163813061302130619880b66032b380b26032609130813090b860b890b680b66032326060b8609890b681b3b130609892b690b6908396b8a3b893b8)) = box11663_0_gram100_run0 := by decide +kernel

private def box11663_0_gram100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_0_gram100_run0.bind (run row11663Orientation.signs 32 0x64324361642032106198609842a5a4936493a29342934093908392632163924393826432823140319321432181302130321080b6928642a54293a283926321636032a2b14391823193212130321091b8a183ba739263916321636132b1302130))).map Grid.toRows)
private def box11663_0_gram100_run32 : Option (Grid 12) := box11663_0_gram100_run32Rows.map Grid.ofRows
private theorem box11663_0_gram100_run32_eq : (box11663_0_gram100_run0.bind (run row11663Orientation.signs 32 0x64324361642032106198609842a5a4936493a29342934093908392632163924393826432823140319321432181302130321080b6928642a54293a283926321636032a2b14391823193212130321091b8a183ba739263916321636132b1302130)) = box11663_0_gram100_run32 := by decide +kernel

private def box11663_0_gram100_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_0_gram100_run32.bind (run row11663Orientation.signs 16 0x64324361642032106198609842a5a4936493a293429340939083926321639243))).map Grid.toRows)
private def box11663_0_gram100_run64 : Option (Grid 12) := box11663_0_gram100_run64Rows.map Grid.ofRows
private theorem box11663_0_gram100_run64_eq : (box11663_0_gram100_run32.bind (run row11663Orientation.signs 16 0x64324361642032106198609842a5a4936493a293429340939083926321639243)) = box11663_0_gram100_run64 := by decide +kernel

private theorem box11663_0_gram100_run : box11663_0_gram98_right.bind (run row11663Orientation.signs 80 0x64324361642032106198609842a5a4936493a29342934093908392632163924393826432823140319321432181302130321080b6928642a54293a283926321636032a2b14391823193212130321091b8a183ba739263916321636132b1302130321061982163813061302130619880b66032b380b26032609130813090b860b890b680b66032326060b8609890b681b3b130609892b690b6908396b8a3b893b8) = box11663_0_gram100_run64 :=
  run_from_eq row11663Orientation.signs 32 48 0x64324361642032106198609842a5a4936493a29342934093908392632163924393826432823140319321432181302130321080b6928642a54293a283926321636032a2b14391823193212130321091b8a183ba739263916321636132b1302130321061982163813061302130619880b66032b380b26032609130813090b860b890b680b66032326060b8609890b681b3b130609892b690b6908396b8a3b893b8 box11663_0_gram100_run0_eq (run_from_eq row11663Orientation.signs 32 16 0x64324361642032106198609842a5a4936493a29342934093908392632163924393826432823140319321432181302130321080b6928642a54293a283926321636032a2b14391823193212130321091b8a183ba739263916321636132b1302130 box11663_0_gram100_run32_eq (box11663_0_gram100_run64_eq))

def box11663_0_gram100 : Tree 12 := .close 80 0x64324361642032106198609842a5a4936493a29342934093908392632163924393826432823140319321432181302130321080b6928642a54293a283926321636032a2b14391823193212130321091b8a183ba739263916321636132b1302130321061982163813061302130619880b66032b380b26032609130813090b860b890b680b66032326060b8609890b681b3b130609892b690b6908396b8a3b893b8
private theorem box11663_0_gram100_checked : box11663_0_gram100.checkToFrom row11663Orientation.signs (fun _ => false) box11663_0_gram98_right = true :=
  Tree.checkToFrom_close_eq box11663_0_gram100_run (by decide +kernel)

def box11663_0_gram98 : Tree 12 := .split 4 0x60b770b3603232b0 8 11 (-108451540909718) box11663_0_gram99 box11663_0_gram100
private theorem box11663_0_gram98_checked : box11663_0_gram98.checkToFrom row11663Orientation.signs (fun _ => false) box11663_0_gram97_left = true :=
  Tree.checkToFrom_split_eq box11663_0_gram98_run box11663_0_gram98_left_eq box11663_0_gram98_right_eq box11663_0_gram99_checked box11663_0_gram100_checked

private theorem box11663_0_gram101_run : box11663_0_gram97_right.bind (run row11663Orientation.signs 0 0x0) = box11663_0_gram97_right :=
  run_from_zero row11663Orientation.signs 0 box11663_0_gram97_right

private def box11663_0_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_0_gram97_right 0 0 8 11 (-108451540909718) false).map Grid.toRows)
private def box11663_0_gram101_left : Option (Grid 12) := box11663_0_gram101_leftRows.map Grid.ofRows
private theorem box11663_0_gram101_left_eq : splitChild? row11663Orientation.signs box11663_0_gram97_right 0 0 8 11 (-108451540909718) false = box11663_0_gram101_left := by decide +kernel

private def box11663_0_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_0_gram97_right 0 0 8 11 (-108451540909718) true).map Grid.toRows)
private def box11663_0_gram101_right : Option (Grid 12) := box11663_0_gram101_rightRows.map Grid.ofRows
private theorem box11663_0_gram101_right_eq : splitChild? row11663Orientation.signs box11663_0_gram97_right 0 0 8 11 (-108451540909718) true = box11663_0_gram101_right := by decide +kernel

private def box11663_0_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_0_gram101_left.bind (run row11663Orientation.signs 1 0xb083))).map Grid.toRows)
private def box11663_0_gram102_run0 : Option (Grid 12) := box11663_0_gram102_run0Rows.map Grid.ofRows
private theorem box11663_0_gram102_run0_eq : (box11663_0_gram101_left.bind (run row11663Orientation.signs 1 0xb083)) = box11663_0_gram102_run0 := by decide +kernel

private theorem box11663_0_gram102_run : box11663_0_gram101_left.bind (run row11663Orientation.signs 1 0xb083) = box11663_0_gram102_run0 :=
  box11663_0_gram102_run0_eq

def box11663_0_gram102 : Tree 12 := .close 1 0xb083
private theorem box11663_0_gram102_checked : box11663_0_gram102.checkToFrom row11663Orientation.signs (fun _ => false) box11663_0_gram101_left = true :=
  Tree.checkToFrom_close_eq box11663_0_gram102_run (by decide +kernel)

private def box11663_0_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_0_gram101_right.bind (run row11663Orientation.signs 2 0x213032b0))).map Grid.toRows)
private def box11663_0_gram103_run0 : Option (Grid 12) := box11663_0_gram103_run0Rows.map Grid.ofRows
private theorem box11663_0_gram103_run0_eq : (box11663_0_gram101_right.bind (run row11663Orientation.signs 2 0x213032b0)) = box11663_0_gram103_run0 := by decide +kernel

private theorem box11663_0_gram103_run : box11663_0_gram101_right.bind (run row11663Orientation.signs 2 0x213032b0) = box11663_0_gram103_run0 :=
  box11663_0_gram103_run0_eq

private def box11663_0_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_0_gram103_run0 0 0 3 11 (135270702198088) false).map Grid.toRows)
private def box11663_0_gram103_left : Option (Grid 12) := box11663_0_gram103_leftRows.map Grid.ofRows
private theorem box11663_0_gram103_left_eq : splitChild? row11663Orientation.signs box11663_0_gram103_run0 0 0 3 11 (135270702198088) false = box11663_0_gram103_left := by decide +kernel

private def box11663_0_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_0_gram103_run0 0 0 3 11 (135270702198088) true).map Grid.toRows)
private def box11663_0_gram103_right : Option (Grid 12) := box11663_0_gram103_rightRows.map Grid.ofRows
private theorem box11663_0_gram103_right_eq : splitChild? row11663Orientation.signs box11663_0_gram103_run0 0 0 3 11 (135270702198088) true = box11663_0_gram103_right := by decide +kernel

private def box11663_0_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_0_gram103_left.bind (run row11663Orientation.signs 12 0x3182813282312130321021b882b681b3b26332b0b230b130))).map Grid.toRows)
private def box11663_0_gram104_run0 : Option (Grid 12) := box11663_0_gram104_run0Rows.map Grid.ofRows
private theorem box11663_0_gram104_run0_eq : (box11663_0_gram103_left.bind (run row11663Orientation.signs 12 0x3182813282312130321021b882b681b3b26332b0b230b130)) = box11663_0_gram104_run0 := by decide +kernel

private theorem box11663_0_gram104_run : box11663_0_gram103_left.bind (run row11663Orientation.signs 12 0x3182813282312130321021b882b681b3b26332b0b230b130) = box11663_0_gram104_run0 :=
  box11663_0_gram104_run0_eq

def box11663_0_gram104 : Tree 12 := .close 12 0x3182813282312130321021b882b681b3b26332b0b230b130
private theorem box11663_0_gram104_checked : box11663_0_gram104.checkToFrom row11663Orientation.signs (fun _ => false) box11663_0_gram103_left = true :=
  Tree.checkToFrom_close_eq box11663_0_gram104_run (by decide +kernel)

private def box11663_0_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_0_gram103_right.bind (run row11663Orientation.signs 1 0xb083))).map Grid.toRows)
private def box11663_0_gram105_run0 : Option (Grid 12) := box11663_0_gram105_run0Rows.map Grid.ofRows
private theorem box11663_0_gram105_run0_eq : (box11663_0_gram103_right.bind (run row11663Orientation.signs 1 0xb083)) = box11663_0_gram105_run0 := by decide +kernel

private theorem box11663_0_gram105_run : box11663_0_gram103_right.bind (run row11663Orientation.signs 1 0xb083) = box11663_0_gram105_run0 :=
  box11663_0_gram105_run0_eq

def box11663_0_gram105 : Tree 12 := .close 1 0xb083
private theorem box11663_0_gram105_checked : box11663_0_gram105.checkToFrom row11663Orientation.signs (fun _ => false) box11663_0_gram103_right = true :=
  Tree.checkToFrom_close_eq box11663_0_gram105_run (by decide +kernel)

def box11663_0_gram103 : Tree 12 := .split 2 0x213032b0 3 11 (135270702198088) box11663_0_gram104 box11663_0_gram105
private theorem box11663_0_gram103_checked : box11663_0_gram103.checkToFrom row11663Orientation.signs (fun _ => false) box11663_0_gram101_right = true :=
  Tree.checkToFrom_split_eq box11663_0_gram103_run box11663_0_gram103_left_eq box11663_0_gram103_right_eq box11663_0_gram104_checked box11663_0_gram105_checked

def box11663_0_gram101 : Tree 12 := .split 0 0x0 8 11 (-108451540909718) box11663_0_gram102 box11663_0_gram103
private theorem box11663_0_gram101_checked : box11663_0_gram101.checkToFrom row11663Orientation.signs (fun _ => false) box11663_0_gram97_right = true :=
  Tree.checkToFrom_split_eq box11663_0_gram101_run box11663_0_gram101_left_eq box11663_0_gram101_right_eq box11663_0_gram102_checked box11663_0_gram103_checked

def box11663_0_gram97 : Tree 12 := .split 9 0x7083b3a787b376b3a3b8b3a7b863a3b882b6 0 11 (164815265549647) box11663_0_gram98 box11663_0_gram101
private theorem box11663_0_gram97_checked : box11663_0_gram97.checkToFrom row11663Orientation.signs (fun _ => false) box11663_0_gram96_left = true :=
  Tree.checkToFrom_split_eq box11663_0_gram97_run box11663_0_gram97_left_eq box11663_0_gram97_right_eq box11663_0_gram98_checked box11663_0_gram101_checked

private theorem box11663_0_gram106_run : box11663_0_gram96_right.bind (run row11663Orientation.signs 0 0x0) = box11663_0_gram96_right :=
  run_from_zero row11663Orientation.signs 0 box11663_0_gram96_right

private def box11663_0_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_0_gram96_right 0 0 3 11 (156520458802562) false).map Grid.toRows)
private def box11663_0_gram106_left : Option (Grid 12) := box11663_0_gram106_leftRows.map Grid.ofRows
private theorem box11663_0_gram106_left_eq : splitChild? row11663Orientation.signs box11663_0_gram96_right 0 0 3 11 (156520458802562) false = box11663_0_gram106_left := by decide +kernel

private def box11663_0_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_0_gram96_right 0 0 3 11 (156520458802562) true).map Grid.toRows)
private def box11663_0_gram106_right : Option (Grid 12) := box11663_0_gram106_rightRows.map Grid.ofRows
private theorem box11663_0_gram106_right_eq : splitChild? row11663Orientation.signs box11663_0_gram96_right 0 0 3 11 (156520458802562) true = box11663_0_gram106_right := by decide +kernel

private theorem box11663_0_gram107_run : box11663_0_gram106_left.bind (run row11663Orientation.signs 0 0x0) = box11663_0_gram106_left :=
  run_from_zero row11663Orientation.signs 0 box11663_0_gram106_left

private def box11663_0_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_0_gram106_left 0 0 0 11 (164815265549647) false).map Grid.toRows)
private def box11663_0_gram107_left : Option (Grid 12) := box11663_0_gram107_leftRows.map Grid.ofRows
private theorem box11663_0_gram107_left_eq : splitChild? row11663Orientation.signs box11663_0_gram106_left 0 0 0 11 (164815265549647) false = box11663_0_gram107_left := by decide +kernel

private def box11663_0_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_0_gram106_left 0 0 0 11 (164815265549647) true).map Grid.toRows)
private def box11663_0_gram107_right : Option (Grid 12) := box11663_0_gram107_rightRows.map Grid.ofRows
private theorem box11663_0_gram107_right_eq : splitChild? row11663Orientation.signs box11663_0_gram106_left 0 0 0 11 (164815265549647) true = box11663_0_gram107_right := by decide +kernel

private theorem box11663_0_gram108_run : box11663_0_gram107_left.bind (run row11663Orientation.signs 0 0x0) = box11663_0_gram107_left :=
  run_from_zero row11663Orientation.signs 0 box11663_0_gram107_left

private def box11663_0_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_0_gram107_left 0 0 8 11 (-46036163670493) false).map Grid.toRows)
private def box11663_0_gram108_left : Option (Grid 12) := box11663_0_gram108_leftRows.map Grid.ofRows
private theorem box11663_0_gram108_left_eq : splitChild? row11663Orientation.signs box11663_0_gram107_left 0 0 8 11 (-46036163670493) false = box11663_0_gram108_left := by decide +kernel

private def box11663_0_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_0_gram107_left 0 0 8 11 (-46036163670493) true).map Grid.toRows)
private def box11663_0_gram108_right : Option (Grid 12) := box11663_0_gram108_rightRows.map Grid.ofRows
private theorem box11663_0_gram108_right_eq : splitChild? row11663Orientation.signs box11663_0_gram107_left 0 0 8 11 (-46036163670493) true = box11663_0_gram108_right := by decide +kernel

private def box11663_0_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_0_gram108_left.bind (run row11663Orientation.signs 5 0x64b996b893b890b882b6))).map Grid.toRows)
private def box11663_0_gram109_run0 : Option (Grid 12) := box11663_0_gram109_run0Rows.map Grid.ofRows
private theorem box11663_0_gram109_run0_eq : (box11663_0_gram108_left.bind (run row11663Orientation.signs 5 0x64b996b893b890b882b6)) = box11663_0_gram109_run0 := by decide +kernel

private theorem box11663_0_gram109_run : box11663_0_gram108_left.bind (run row11663Orientation.signs 5 0x64b996b893b890b882b6) = box11663_0_gram109_run0 :=
  box11663_0_gram109_run0_eq

private def box11663_0_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_0_gram109_run0 0 0 3 11 (132702028681120) false).map Grid.toRows)
private def box11663_0_gram109_left : Option (Grid 12) := box11663_0_gram109_leftRows.map Grid.ofRows
private theorem box11663_0_gram109_left_eq : splitChild? row11663Orientation.signs box11663_0_gram109_run0 0 0 3 11 (132702028681120) false = box11663_0_gram109_left := by decide +kernel

private def box11663_0_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_0_gram109_run0 0 0 3 11 (132702028681120) true).map Grid.toRows)
private def box11663_0_gram109_right : Option (Grid 12) := box11663_0_gram109_rightRows.map Grid.ofRows
private theorem box11663_0_gram109_right_eq : splitChild? row11663Orientation.signs box11663_0_gram109_run0 0 0 3 11 (132702028681120) true = box11663_0_gram109_right := by decide +kernel

private def box11663_0_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_0_gram109_left.bind (run row11663Orientation.signs 11 0x213092b6b26332b0b26332b0b26332b06130b26332b0))).map Grid.toRows)
private def box11663_0_gram110_run0 : Option (Grid 12) := box11663_0_gram110_run0Rows.map Grid.ofRows
private theorem box11663_0_gram110_run0_eq : (box11663_0_gram109_left.bind (run row11663Orientation.signs 11 0x213092b6b26332b0b26332b0b26332b06130b26332b0)) = box11663_0_gram110_run0 := by decide +kernel

private theorem box11663_0_gram110_run : box11663_0_gram109_left.bind (run row11663Orientation.signs 11 0x213092b6b26332b0b26332b0b26332b06130b26332b0) = box11663_0_gram110_run0 :=
  box11663_0_gram110_run0_eq

private def box11663_0_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_0_gram110_run0 0 0 0 11 (145144238801747) false).map Grid.toRows)
private def box11663_0_gram110_left : Option (Grid 12) := box11663_0_gram110_leftRows.map Grid.ofRows
private theorem box11663_0_gram110_left_eq : splitChild? row11663Orientation.signs box11663_0_gram110_run0 0 0 0 11 (145144238801747) false = box11663_0_gram110_left := by decide +kernel

private def box11663_0_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_0_gram110_run0 0 0 0 11 (145144238801747) true).map Grid.toRows)
private def box11663_0_gram110_right : Option (Grid 12) := box11663_0_gram110_rightRows.map Grid.ofRows
private theorem box11663_0_gram110_right_eq : splitChild? row11663Orientation.signs box11663_0_gram110_run0 0 0 0 11 (145144238801747) true = box11663_0_gram110_right := by decide +kernel

private def box11663_0_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_0_gram110_left.bind (run row11663Orientation.signs 32 0x6432432121a942a5a194a2546493a29342939243a4524361a4909380619890b642a56493a2934293a1839083a0739263a392a092a06264329132613240319321432193802130609890b680b642a5a693a2934293926360324391932132b09380213090b8609890b680b6b28692869263a39291326032932182b032b02130609890b6b286928681b370b39132603282b032b0b130))).map Grid.toRows)
private def box11663_0_gram111_run0 : Option (Grid 12) := box11663_0_gram111_run0Rows.map Grid.ofRows
private theorem box11663_0_gram111_run0_eq : (box11663_0_gram110_left.bind (run row11663Orientation.signs 32 0x6432432121a942a5a194a2546493a29342939243a4524361a4909380619890b642a56493a2934293a1839083a0739263a392a092a06264329132613240319321432193802130609890b680b642a5a693a2934293926360324391932132b09380213090b8609890b680b6b28692869263a39291326032932182b032b02130609890b6b286928681b370b39132603282b032b0b130)) = box11663_0_gram111_run0 := by decide +kernel

private def box11663_0_gram111_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_0_gram111_run0.bind (run row11663Orientation.signs 32 0x6432432121a942a5a194a2546493a29342939243a4524361a4909380619890b642a56493a2934293a1839083a0739263a392a092a06264329132613240319321432193802130609890b680b642a5a693a2934293))).map Grid.toRows)
private def box11663_0_gram111_run32 : Option (Grid 12) := box11663_0_gram111_run32Rows.map Grid.ofRows
private theorem box11663_0_gram111_run32_eq : (box11663_0_gram111_run0.bind (run row11663Orientation.signs 32 0x6432432121a942a5a194a2546493a29342939243a4524361a4909380619890b642a56493a2934293a1839083a0739263a392a092a06264329132613240319321432193802130609890b680b642a5a693a2934293)) = box11663_0_gram111_run32 := by decide +kernel

private def box11663_0_gram111_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_0_gram111_run32.bind (run row11663Orientation.signs 10 0x6432432121a942a5a194a2546493a29342939243))).map Grid.toRows)
private def box11663_0_gram111_run64 : Option (Grid 12) := box11663_0_gram111_run64Rows.map Grid.ofRows
private theorem box11663_0_gram111_run64_eq : (box11663_0_gram111_run32.bind (run row11663Orientation.signs 10 0x6432432121a942a5a194a2546493a29342939243)) = box11663_0_gram111_run64 := by decide +kernel

private theorem box11663_0_gram111_run : box11663_0_gram110_left.bind (run row11663Orientation.signs 74 0x6432432121a942a5a194a2546493a29342939243a4524361a4909380619890b642a56493a2934293a1839083a0739263a392a092a06264329132613240319321432193802130609890b680b642a5a693a2934293926360324391932132b09380213090b8609890b680b6b28692869263a39291326032932182b032b02130609890b6b286928681b370b39132603282b032b0b130) = box11663_0_gram111_run64 :=
  run_from_eq row11663Orientation.signs 32 42 0x6432432121a942a5a194a2546493a29342939243a4524361a4909380619890b642a56493a2934293a1839083a0739263a392a092a06264329132613240319321432193802130609890b680b642a5a693a2934293926360324391932132b09380213090b8609890b680b6b28692869263a39291326032932182b032b02130609890b6b286928681b370b39132603282b032b0b130 box11663_0_gram111_run0_eq (run_from_eq row11663Orientation.signs 32 10 0x6432432121a942a5a194a2546493a29342939243a4524361a4909380619890b642a56493a2934293a1839083a0739263a392a092a06264329132613240319321432193802130609890b680b642a5a693a2934293 box11663_0_gram111_run32_eq (box11663_0_gram111_run64_eq))

def box11663_0_gram111 : Tree 12 := .close 74 0x6432432121a942a5a194a2546493a29342939243a4524361a4909380619890b642a56493a2934293a1839083a0739263a392a092a06264329132613240319321432193802130609890b680b642a5a693a2934293926360324391932132b09380213090b8609890b680b6b28692869263a39291326032932182b032b02130609890b6b286928681b370b39132603282b032b0b130
private theorem box11663_0_gram111_checked : box11663_0_gram111.checkToFrom row11663Orientation.signs (fun _ => false) box11663_0_gram110_left = true :=
  Tree.checkToFrom_close_eq box11663_0_gram111_run (by decide +kernel)

private def box11663_0_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_0_gram110_right.bind (run row11663Orientation.signs 22 0x42a5a493a2934293a392432132b042a5a2934293218343919321213092b682b681b3b263913232b0b230b130))).map Grid.toRows)
private def box11663_0_gram112_run0 : Option (Grid 12) := box11663_0_gram112_run0Rows.map Grid.ofRows
private theorem box11663_0_gram112_run0_eq : (box11663_0_gram110_right.bind (run row11663Orientation.signs 22 0x42a5a493a2934293a392432132b042a5a2934293218343919321213092b682b681b3b263913232b0b230b130)) = box11663_0_gram112_run0 := by decide +kernel

private theorem box11663_0_gram112_run : box11663_0_gram110_right.bind (run row11663Orientation.signs 22 0x42a5a493a2934293a392432132b042a5a2934293218343919321213092b682b681b3b263913232b0b230b130) = box11663_0_gram112_run0 :=
  box11663_0_gram112_run0_eq

def box11663_0_gram112 : Tree 12 := .close 22 0x42a5a493a2934293a392432132b042a5a2934293218343919321213092b682b681b3b263913232b0b230b130
private theorem box11663_0_gram112_checked : box11663_0_gram112.checkToFrom row11663Orientation.signs (fun _ => false) box11663_0_gram110_right = true :=
  Tree.checkToFrom_close_eq box11663_0_gram112_run (by decide +kernel)

def box11663_0_gram110 : Tree 12 := .split 11 0x213092b6b26332b0b26332b0b26332b06130b26332b0 0 11 (145144238801747) box11663_0_gram111 box11663_0_gram112
private theorem box11663_0_gram110_checked : box11663_0_gram110.checkToFrom row11663Orientation.signs (fun _ => false) box11663_0_gram109_left = true :=
  Tree.checkToFrom_split_eq box11663_0_gram110_run box11663_0_gram110_left_eq box11663_0_gram110_right_eq box11663_0_gram111_checked box11663_0_gram112_checked

private def box11663_0_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_0_gram109_right.bind (run row11663Orientation.signs 1 0x63b7))).map Grid.toRows)
private def box11663_0_gram113_run0 : Option (Grid 12) := box11663_0_gram113_run0Rows.map Grid.ofRows
private theorem box11663_0_gram113_run0_eq : (box11663_0_gram109_right.bind (run row11663Orientation.signs 1 0x63b7)) = box11663_0_gram113_run0 := by decide +kernel

private theorem box11663_0_gram113_run : box11663_0_gram109_right.bind (run row11663Orientation.signs 1 0x63b7) = box11663_0_gram113_run0 :=
  box11663_0_gram113_run0_eq

def box11663_0_gram113 : Tree 12 := .close 1 0x63b7
private theorem box11663_0_gram113_checked : box11663_0_gram113.checkToFrom row11663Orientation.signs (fun _ => false) box11663_0_gram109_right = true :=
  Tree.checkToFrom_close_eq box11663_0_gram113_run (by decide +kernel)

def box11663_0_gram109 : Tree 12 := .split 5 0x64b996b893b890b882b6 3 11 (132702028681120) box11663_0_gram110 box11663_0_gram113
private theorem box11663_0_gram109_checked : box11663_0_gram109.checkToFrom row11663Orientation.signs (fun _ => false) box11663_0_gram108_left = true :=
  Tree.checkToFrom_split_eq box11663_0_gram109_run box11663_0_gram109_left_eq box11663_0_gram109_right_eq box11663_0_gram110_checked box11663_0_gram113_checked

private def box11663_0_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_0_gram108_right.bind (run row11663Orientation.signs 1 0xb986))).map Grid.toRows)
private def box11663_0_gram114_run0 : Option (Grid 12) := box11663_0_gram114_run0Rows.map Grid.ofRows
private theorem box11663_0_gram114_run0_eq : (box11663_0_gram108_right.bind (run row11663Orientation.signs 1 0xb986)) = box11663_0_gram114_run0 := by decide +kernel

private theorem box11663_0_gram114_run : box11663_0_gram108_right.bind (run row11663Orientation.signs 1 0xb986) = box11663_0_gram114_run0 :=
  box11663_0_gram114_run0_eq

def box11663_0_gram114 : Tree 12 := .close 1 0xb986
private theorem box11663_0_gram114_checked : box11663_0_gram114.checkToFrom row11663Orientation.signs (fun _ => false) box11663_0_gram108_right = true :=
  Tree.checkToFrom_close_eq box11663_0_gram114_run (by decide +kernel)

def box11663_0_gram108 : Tree 12 := .split 0 0x0 8 11 (-46036163670493) box11663_0_gram109 box11663_0_gram114
private theorem box11663_0_gram108_checked : box11663_0_gram108.checkToFrom row11663Orientation.signs (fun _ => false) box11663_0_gram107_left = true :=
  Tree.checkToFrom_split_eq box11663_0_gram108_run box11663_0_gram108_left_eq box11663_0_gram108_right_eq box11663_0_gram109_checked box11663_0_gram114_checked

private theorem box11663_0_gram115_run : box11663_0_gram107_right.bind (run row11663Orientation.signs 0 0x0) = box11663_0_gram107_right :=
  run_from_zero row11663Orientation.signs 0 box11663_0_gram107_right

private def box11663_0_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_0_gram107_right 0 0 8 11 (-46036163670493) false).map Grid.toRows)
private def box11663_0_gram115_left : Option (Grid 12) := box11663_0_gram115_leftRows.map Grid.ofRows
private theorem box11663_0_gram115_left_eq : splitChild? row11663Orientation.signs box11663_0_gram107_right 0 0 8 11 (-46036163670493) false = box11663_0_gram115_left := by decide +kernel

private def box11663_0_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_0_gram107_right 0 0 8 11 (-46036163670493) true).map Grid.toRows)
private def box11663_0_gram115_right : Option (Grid 12) := box11663_0_gram115_rightRows.map Grid.ofRows
private theorem box11663_0_gram115_right_eq : splitChild? row11663Orientation.signs box11663_0_gram107_right 0 0 8 11 (-46036163670493) true = box11663_0_gram115_right := by decide +kernel

private def box11663_0_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_0_gram115_left.bind (run row11663Orientation.signs 2 0x96b893b8))).map Grid.toRows)
private def box11663_0_gram116_run0 : Option (Grid 12) := box11663_0_gram116_run0Rows.map Grid.ofRows
private theorem box11663_0_gram116_run0_eq : (box11663_0_gram115_left.bind (run row11663Orientation.signs 2 0x96b893b8)) = box11663_0_gram116_run0 := by decide +kernel

private theorem box11663_0_gram116_run : box11663_0_gram115_left.bind (run row11663Orientation.signs 2 0x96b893b8) = box11663_0_gram116_run0 :=
  box11663_0_gram116_run0_eq

private def box11663_0_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_0_gram116_run0 0 0 3 11 (132702028681120) false).map Grid.toRows)
private def box11663_0_gram116_left : Option (Grid 12) := box11663_0_gram116_leftRows.map Grid.ofRows
private theorem box11663_0_gram116_left_eq : splitChild? row11663Orientation.signs box11663_0_gram116_run0 0 0 3 11 (132702028681120) false = box11663_0_gram116_left := by decide +kernel

private def box11663_0_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_0_gram116_run0 0 0 3 11 (132702028681120) true).map Grid.toRows)
private def box11663_0_gram116_right : Option (Grid 12) := box11663_0_gram116_rightRows.map Grid.ofRows
private theorem box11663_0_gram116_right_eq : splitChild? row11663Orientation.signs box11663_0_gram116_run0 0 0 3 11 (132702028681120) true = box11663_0_gram116_right := by decide +kernel

private def box11663_0_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_0_gram116_left.bind (run row11663Orientation.signs 32 0xa254a4934293a283a38293828231932143212130321042a54293a2832183a3924391823193212130321092b6218381728732913272b172b032b0b280213092b682b672b687b3b26332b0b230b130))).map Grid.toRows)
private def box11663_0_gram117_run0 : Option (Grid 12) := box11663_0_gram117_run0Rows.map Grid.ofRows
private theorem box11663_0_gram117_run0_eq : (box11663_0_gram116_left.bind (run row11663Orientation.signs 32 0xa254a4934293a283a38293828231932143212130321042a54293a2832183a3924391823193212130321092b6218381728732913272b172b032b0b280213092b682b672b687b3b26332b0b230b130)) = box11663_0_gram117_run0 := by decide +kernel

private def box11663_0_gram117_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_0_gram117_run0.bind (run row11663Orientation.signs 7 0xa254a4934293a283a38293828231))).map Grid.toRows)
private def box11663_0_gram117_run32 : Option (Grid 12) := box11663_0_gram117_run32Rows.map Grid.ofRows
private theorem box11663_0_gram117_run32_eq : (box11663_0_gram117_run0.bind (run row11663Orientation.signs 7 0xa254a4934293a283a38293828231)) = box11663_0_gram117_run32 := by decide +kernel

private theorem box11663_0_gram117_run : box11663_0_gram116_left.bind (run row11663Orientation.signs 39 0xa254a4934293a283a38293828231932143212130321042a54293a2832183a3924391823193212130321092b6218381728732913272b172b032b0b280213092b682b672b687b3b26332b0b230b130) = box11663_0_gram117_run32 :=
  run_from_eq row11663Orientation.signs 32 7 0xa254a4934293a283a38293828231932143212130321042a54293a2832183a3924391823193212130321092b6218381728732913272b172b032b0b280213092b682b672b687b3b26332b0b230b130 box11663_0_gram117_run0_eq (box11663_0_gram117_run32_eq)

def box11663_0_gram117 : Tree 12 := .close 39 0xa254a4934293a283a38293828231932143212130321042a54293a2832183a3924391823193212130321092b6218381728732913272b172b032b0b280213092b682b672b687b3b26332b0b230b130
private theorem box11663_0_gram117_checked : box11663_0_gram117.checkToFrom row11663Orientation.signs (fun _ => false) box11663_0_gram116_left = true :=
  Tree.checkToFrom_close_eq box11663_0_gram117_run (by decide +kernel)

private def box11663_0_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_0_gram116_right.bind (run row11663Orientation.signs 1 0x63b7))).map Grid.toRows)
private def box11663_0_gram118_run0 : Option (Grid 12) := box11663_0_gram118_run0Rows.map Grid.ofRows
private theorem box11663_0_gram118_run0_eq : (box11663_0_gram116_right.bind (run row11663Orientation.signs 1 0x63b7)) = box11663_0_gram118_run0 := by decide +kernel

private theorem box11663_0_gram118_run : box11663_0_gram116_right.bind (run row11663Orientation.signs 1 0x63b7) = box11663_0_gram118_run0 :=
  box11663_0_gram118_run0_eq

def box11663_0_gram118 : Tree 12 := .close 1 0x63b7
private theorem box11663_0_gram118_checked : box11663_0_gram118.checkToFrom row11663Orientation.signs (fun _ => false) box11663_0_gram116_right = true :=
  Tree.checkToFrom_close_eq box11663_0_gram118_run (by decide +kernel)

def box11663_0_gram116 : Tree 12 := .split 2 0x96b893b8 3 11 (132702028681120) box11663_0_gram117 box11663_0_gram118
private theorem box11663_0_gram116_checked : box11663_0_gram116.checkToFrom row11663Orientation.signs (fun _ => false) box11663_0_gram115_left = true :=
  Tree.checkToFrom_split_eq box11663_0_gram116_run box11663_0_gram116_left_eq box11663_0_gram116_right_eq box11663_0_gram117_checked box11663_0_gram118_checked

private def box11663_0_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_0_gram115_right.bind (run row11663Orientation.signs 1 0xb986))).map Grid.toRows)
private def box11663_0_gram119_run0 : Option (Grid 12) := box11663_0_gram119_run0Rows.map Grid.ofRows
private theorem box11663_0_gram119_run0_eq : (box11663_0_gram115_right.bind (run row11663Orientation.signs 1 0xb986)) = box11663_0_gram119_run0 := by decide +kernel

private theorem box11663_0_gram119_run : box11663_0_gram115_right.bind (run row11663Orientation.signs 1 0xb986) = box11663_0_gram119_run0 :=
  box11663_0_gram119_run0_eq

def box11663_0_gram119 : Tree 12 := .close 1 0xb986
private theorem box11663_0_gram119_checked : box11663_0_gram119.checkToFrom row11663Orientation.signs (fun _ => false) box11663_0_gram115_right = true :=
  Tree.checkToFrom_close_eq box11663_0_gram119_run (by decide +kernel)

def box11663_0_gram115 : Tree 12 := .split 0 0x0 8 11 (-46036163670493) box11663_0_gram116 box11663_0_gram119
private theorem box11663_0_gram115_checked : box11663_0_gram115.checkToFrom row11663Orientation.signs (fun _ => false) box11663_0_gram107_right = true :=
  Tree.checkToFrom_split_eq box11663_0_gram115_run box11663_0_gram115_left_eq box11663_0_gram115_right_eq box11663_0_gram116_checked box11663_0_gram119_checked

def box11663_0_gram107 : Tree 12 := .split 0 0x0 0 11 (164815265549647) box11663_0_gram108 box11663_0_gram115
private theorem box11663_0_gram107_checked : box11663_0_gram107.checkToFrom row11663Orientation.signs (fun _ => false) box11663_0_gram106_left = true :=
  Tree.checkToFrom_split_eq box11663_0_gram107_run box11663_0_gram107_left_eq box11663_0_gram107_right_eq box11663_0_gram108_checked box11663_0_gram115_checked

private def box11663_0_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_0_gram106_right.bind (run row11663Orientation.signs 1 0x63b7))).map Grid.toRows)
private def box11663_0_gram120_run0 : Option (Grid 12) := box11663_0_gram120_run0Rows.map Grid.ofRows
private theorem box11663_0_gram120_run0_eq : (box11663_0_gram106_right.bind (run row11663Orientation.signs 1 0x63b7)) = box11663_0_gram120_run0 := by decide +kernel

private theorem box11663_0_gram120_run : box11663_0_gram106_right.bind (run row11663Orientation.signs 1 0x63b7) = box11663_0_gram120_run0 :=
  box11663_0_gram120_run0_eq

def box11663_0_gram120 : Tree 12 := .close 1 0x63b7
private theorem box11663_0_gram120_checked : box11663_0_gram120.checkToFrom row11663Orientation.signs (fun _ => false) box11663_0_gram106_right = true :=
  Tree.checkToFrom_close_eq box11663_0_gram120_run (by decide +kernel)

def box11663_0_gram106 : Tree 12 := .split 0 0x0 3 11 (156520458802562) box11663_0_gram107 box11663_0_gram120
private theorem box11663_0_gram106_checked : box11663_0_gram106.checkToFrom row11663Orientation.signs (fun _ => false) box11663_0_gram96_right = true :=
  Tree.checkToFrom_split_eq box11663_0_gram106_run box11663_0_gram106_left_eq box11663_0_gram106_right_eq box11663_0_gram107_checked box11663_0_gram120_checked

def box11663_0_gram96 : Tree 12 := .split 0 0x0 8 11 (-78462449267075) box11663_0_gram97 box11663_0_gram106
private theorem box11663_0_gram96_checked : box11663_0_gram96.checkToFrom row11663Orientation.signs (fun _ => false) box11663_0_gram86_right = true :=
  Tree.checkToFrom_split_eq box11663_0_gram96_run box11663_0_gram96_left_eq box11663_0_gram96_right_eq box11663_0_gram97_checked box11663_0_gram106_checked

def box11663_0_gram86 : Tree 12 := .split 3 0xa3b763b7b263 0 11 (125473212053848) box11663_0_gram87 box11663_0_gram96
theorem box11663_0_gram86_checked : box11663_0_gram86.checkToFrom row11663Orientation.signs (fun _ => false) box11663_0_gram28_right = true :=
  Tree.checkToFrom_split_eq box11663_0_gram86_run box11663_0_gram86_left_eq box11663_0_gram86_right_eq box11663_0_gram87_checked box11663_0_gram96_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
