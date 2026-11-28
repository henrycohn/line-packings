module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box09.Bounds

/-! # Gram checks for row 21995 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21995_9_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram162_left.bind (run row21995Orientation.signs 8 0x21303210213032107385703221505310))).map Grid.toRows)
private def box21995_9_gram163_run0 : Option (Grid 12) := box21995_9_gram163_run0Rows.map Grid.ofRows
private theorem box21995_9_gram163_run0_eq : (box21995_9_gram162_left.bind (run row21995Orientation.signs 8 0x21303210213032107385703221505310)) = box21995_9_gram163_run0 := by decide +kernel

private theorem box21995_9_gram163_run : box21995_9_gram162_left.bind (run row21995Orientation.signs 8 0x21303210213032107385703221505310) = box21995_9_gram163_run0 :=
  box21995_9_gram163_run0_eq

private def box21995_9_gram163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram163_run0 0 0 1 11 (126316726185708) false).map Grid.toRows)
private def box21995_9_gram163_left : Option (Grid 12) := box21995_9_gram163_leftRows.map Grid.ofRows
private theorem box21995_9_gram163_left_eq : splitChild? row21995Orientation.signs box21995_9_gram163_run0 0 0 1 11 (126316726185708) false = box21995_9_gram163_left := by decide +kernel

private def box21995_9_gram163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram163_run0 0 0 1 11 (126316726185708) true).map Grid.toRows)
private def box21995_9_gram163_right : Option (Grid 12) := box21995_9_gram163_rightRows.map Grid.ofRows
private theorem box21995_9_gram163_right_eq : splitChild? row21995Orientation.signs box21995_9_gram163_run0 0 0 1 11 (126316726185708) true = box21995_9_gram163_right := by decide +kernel

private theorem box21995_9_gram164_run : box21995_9_gram163_left.bind (run row21995Orientation.signs 0 0x0) = box21995_9_gram163_left :=
  run_from_zero row21995Orientation.signs 0 box21995_9_gram163_left

private def box21995_9_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram163_left 0 0 0 5 (175242808594945) false).map Grid.toRows)
private def box21995_9_gram164_left : Option (Grid 12) := box21995_9_gram164_leftRows.map Grid.ofRows
private theorem box21995_9_gram164_left_eq : splitChild? row21995Orientation.signs box21995_9_gram163_left 0 0 0 5 (175242808594945) false = box21995_9_gram164_left := by decide +kernel

private def box21995_9_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram163_left 0 0 0 5 (175242808594945) true).map Grid.toRows)
private def box21995_9_gram164_right : Option (Grid 12) := box21995_9_gram164_rightRows.map Grid.ofRows
private theorem box21995_9_gram164_right_eq : splitChild? row21995Orientation.signs box21995_9_gram163_left 0 0 0 5 (175242808594945) true = box21995_9_gram164_right := by decide +kernel

private def box21995_9_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram164_left.bind (run row21995Orientation.signs 32 0x73857532b460738560b2753271329781b6907120321097b8738598b360b2b7327532b251b69021303210738560b275327132b251b69021303210738560b27532b251b6902130321060b2b251b32191b0b69021303210738580537053a0b27532b251b05121505310))).map Grid.toRows)
private def box21995_9_gram165_run0 : Option (Grid 12) := box21995_9_gram165_run0Rows.map Grid.ofRows
private theorem box21995_9_gram165_run0_eq : (box21995_9_gram164_left.bind (run row21995Orientation.signs 32 0x73857532b460738560b2753271329781b6907120321097b8738598b360b2b7327532b251b69021303210738560b275327132b251b69021303210738560b27532b251b6902130321060b2b251b32191b0b69021303210738580537053a0b27532b251b05121505310)) = box21995_9_gram165_run0 := by decide +kernel

private def box21995_9_gram165_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram165_run0.bind (run row21995Orientation.signs 20 0x73857532b460738560b2753271329781b6907120321097b8738598b360b2b7327532b251b6902130))).map Grid.toRows)
private def box21995_9_gram165_run32 : Option (Grid 12) := box21995_9_gram165_run32Rows.map Grid.ofRows
private theorem box21995_9_gram165_run32_eq : (box21995_9_gram165_run0.bind (run row21995Orientation.signs 20 0x73857532b460738560b2753271329781b6907120321097b8738598b360b2b7327532b251b6902130)) = box21995_9_gram165_run32 := by decide +kernel

private theorem box21995_9_gram165_run : box21995_9_gram164_left.bind (run row21995Orientation.signs 52 0x73857532b460738560b2753271329781b6907120321097b8738598b360b2b7327532b251b69021303210738560b275327132b251b69021303210738560b27532b251b6902130321060b2b251b32191b0b69021303210738580537053a0b27532b251b05121505310) = box21995_9_gram165_run32 :=
  run_from_eq row21995Orientation.signs 32 20 0x73857532b460738560b2753271329781b6907120321097b8738598b360b2b7327532b251b69021303210738560b275327132b251b69021303210738560b27532b251b6902130321060b2b251b32191b0b69021303210738580537053a0b27532b251b05121505310 box21995_9_gram165_run0_eq (box21995_9_gram165_run32_eq)

private def box21995_9_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram165_run32 0 0 1 11 (120594541778830) false).map Grid.toRows)
private def box21995_9_gram165_left : Option (Grid 12) := box21995_9_gram165_leftRows.map Grid.ofRows
private theorem box21995_9_gram165_left_eq : splitChild? row21995Orientation.signs box21995_9_gram165_run32 0 0 1 11 (120594541778830) false = box21995_9_gram165_left := by decide +kernel

private def box21995_9_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram165_run32 0 0 1 11 (120594541778830) true).map Grid.toRows)
private def box21995_9_gram165_right : Option (Grid 12) := box21995_9_gram165_rightRows.map Grid.ofRows
private theorem box21995_9_gram165_right_eq : splitChild? row21995Orientation.signs box21995_9_gram165_run32 0 0 1 11 (120594541778830) true = box21995_9_gram165_right := by decide +kernel

private def box21995_9_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram165_left.bind (run row21995Orientation.signs 32 0x917676a461a4a174764242b17491978198719741a6b0b4a0b690b460946074ba71baa197a09742967194a164a06461b260b2b732978194719741a6b0b690b4609460921074baa097a0877385719460b2b7327532a091978194719741b32191b0b690b4609460b720b31074ba97b8a197738598b360b2b732753290b1a891b351b251b051b321))).map Grid.toRows)
private def box21995_9_gram166_run0 : Option (Grid 12) := box21995_9_gram166_run0Rows.map Grid.ofRows
private theorem box21995_9_gram166_run0_eq : (box21995_9_gram165_left.bind (run row21995Orientation.signs 32 0x917676a461a4a174764242b17491978198719741a6b0b4a0b690b460946074ba71baa197a09742967194a164a06461b260b2b732978194719741a6b0b690b4609460921074baa097a0877385719460b2b7327532a091978194719741b32191b0b690b4609460b720b31074ba97b8a197738598b360b2b732753290b1a891b351b251b051b321)) = box21995_9_gram166_run0 := by decide +kernel

private def box21995_9_gram166_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram166_run0.bind (run row21995Orientation.signs 32 0x917676a461a4a174764242b17491978198719741a6b0b4a0b690b460946074ba71baa197a09742967194a164a06461b260b2b732978194719741a6b0b690b4609460921074ba))).map Grid.toRows)
private def box21995_9_gram166_run32 : Option (Grid 12) := box21995_9_gram166_run32Rows.map Grid.ofRows
private theorem box21995_9_gram166_run32_eq : (box21995_9_gram166_run0.bind (run row21995Orientation.signs 32 0x917676a461a4a174764242b17491978198719741a6b0b4a0b690b460946074ba71baa197a09742967194a164a06461b260b2b732978194719741a6b0b690b4609460921074ba)) = box21995_9_gram166_run32 := by decide +kernel

private def box21995_9_gram166_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram166_run32.bind (run row21995Orientation.signs 3 0x917676a461a4))).map Grid.toRows)
private def box21995_9_gram166_run64 : Option (Grid 12) := box21995_9_gram166_run64Rows.map Grid.ofRows
private theorem box21995_9_gram166_run64_eq : (box21995_9_gram166_run32.bind (run row21995Orientation.signs 3 0x917676a461a4)) = box21995_9_gram166_run64 := by decide +kernel

private theorem box21995_9_gram166_run : box21995_9_gram165_left.bind (run row21995Orientation.signs 67 0x917676a461a4a174764242b17491978198719741a6b0b4a0b690b460946074ba71baa197a09742967194a164a06461b260b2b732978194719741a6b0b690b4609460921074baa097a0877385719460b2b7327532a091978194719741b32191b0b690b4609460b720b31074ba97b8a197738598b360b2b732753290b1a891b351b251b051b321) = box21995_9_gram166_run64 :=
  run_from_eq row21995Orientation.signs 32 35 0x917676a461a4a174764242b17491978198719741a6b0b4a0b690b460946074ba71baa197a09742967194a164a06461b260b2b732978194719741a6b0b690b4609460921074baa097a0877385719460b2b7327532a091978194719741b32191b0b690b4609460b720b31074ba97b8a197738598b360b2b732753290b1a891b351b251b051b321 box21995_9_gram166_run0_eq (run_from_eq row21995Orientation.signs 32 3 0x917676a461a4a174764242b17491978198719741a6b0b4a0b690b460946074ba71baa197a09742967194a164a06461b260b2b732978194719741a6b0b690b4609460921074ba box21995_9_gram166_run32_eq (box21995_9_gram166_run64_eq))

def box21995_9_gram166 : Tree 12 := .close 67 0x917676a461a4a174764242b17491978198719741a6b0b4a0b690b460946074ba71baa197a09742967194a164a06461b260b2b732978194719741a6b0b690b4609460921074baa097a0877385719460b2b7327532a091978194719741b32191b0b690b4609460b720b31074ba97b8a197738598b360b2b732753290b1a891b351b251b051b321
private theorem box21995_9_gram166_checked : box21995_9_gram166.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram165_left = true :=
  Tree.checkToFrom_close_eq box21995_9_gram166_run (by decide +kernel)

private def box21995_9_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram165_right.bind (run row21995Orientation.signs 32 0xb175b7a471a4a174a16461b274919781a6b0b4a0b460946074baa197a097a087719460b2a891a0919781974191b0b690b460946074baa19760b2b732b351b251b051))).map Grid.toRows)
private def box21995_9_gram167_run0 : Option (Grid 12) := box21995_9_gram167_run0Rows.map Grid.ofRows
private theorem box21995_9_gram167_run0_eq : (box21995_9_gram165_right.bind (run row21995Orientation.signs 32 0xb175b7a471a4a174a16461b274919781a6b0b4a0b460946074baa197a097a087719460b2a891a0919781974191b0b690b460946074baa19760b2b732b351b251b051)) = box21995_9_gram167_run0 := by decide +kernel

private def box21995_9_gram167_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram167_run0.bind (run row21995Orientation.signs 1 0xb175))).map Grid.toRows)
private def box21995_9_gram167_run32 : Option (Grid 12) := box21995_9_gram167_run32Rows.map Grid.ofRows
private theorem box21995_9_gram167_run32_eq : (box21995_9_gram167_run0.bind (run row21995Orientation.signs 1 0xb175)) = box21995_9_gram167_run32 := by decide +kernel

private theorem box21995_9_gram167_run : box21995_9_gram165_right.bind (run row21995Orientation.signs 33 0xb175b7a471a4a174a16461b274919781a6b0b4a0b460946074baa197a097a087719460b2a891a0919781974191b0b690b460946074baa19760b2b732b351b251b051) = box21995_9_gram167_run32 :=
  run_from_eq row21995Orientation.signs 32 1 0xb175b7a471a4a174a16461b274919781a6b0b4a0b460946074baa197a097a087719460b2a891a0919781974191b0b690b460946074baa19760b2b732b351b251b051 box21995_9_gram167_run0_eq (box21995_9_gram167_run32_eq)

def box21995_9_gram167 : Tree 12 := .close 33 0xb175b7a471a4a174a16461b274919781a6b0b4a0b460946074baa197a097a087719460b2a891a0919781974191b0b690b460946074baa19760b2b732b351b251b051
private theorem box21995_9_gram167_checked : box21995_9_gram167.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram165_right = true :=
  Tree.checkToFrom_close_eq box21995_9_gram167_run (by decide +kernel)

def box21995_9_gram165 : Tree 12 := .split 52 0x73857532b460738560b2753271329781b6907120321097b8738598b360b2b7327532b251b69021303210738560b275327132b251b69021303210738560b27532b251b6902130321060b2b251b32191b0b69021303210738580537053a0b27532b251b05121505310 1 11 (120594541778830) box21995_9_gram166 box21995_9_gram167
private theorem box21995_9_gram165_checked : box21995_9_gram165.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram164_left = true :=
  Tree.checkToFrom_split_eq box21995_9_gram165_run box21995_9_gram165_left_eq box21995_9_gram165_right_eq box21995_9_gram166_checked box21995_9_gram167_checked

private def box21995_9_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram164_right.bind (run row21995Orientation.signs 3 0x321021505310))).map Grid.toRows)
private def box21995_9_gram168_run0 : Option (Grid 12) := box21995_9_gram168_run0Rows.map Grid.ofRows
private theorem box21995_9_gram168_run0_eq : (box21995_9_gram164_right.bind (run row21995Orientation.signs 3 0x321021505310)) = box21995_9_gram168_run0 := by decide +kernel

private theorem box21995_9_gram168_run : box21995_9_gram164_right.bind (run row21995Orientation.signs 3 0x321021505310) = box21995_9_gram168_run0 :=
  box21995_9_gram168_run0_eq

private def box21995_9_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram168_run0 0 0 1 11 (120594541778830) false).map Grid.toRows)
private def box21995_9_gram168_left : Option (Grid 12) := box21995_9_gram168_leftRows.map Grid.ofRows
private theorem box21995_9_gram168_left_eq : splitChild? row21995Orientation.signs box21995_9_gram168_run0 0 0 1 11 (120594541778830) false = box21995_9_gram168_left := by decide +kernel

private def box21995_9_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram168_run0 0 0 1 11 (120594541778830) true).map Grid.toRows)
private def box21995_9_gram168_right : Option (Grid 12) := box21995_9_gram168_rightRows.map Grid.ofRows
private theorem box21995_9_gram168_right_eq : splitChild? row21995Orientation.signs box21995_9_gram168_run0 0 0 1 11 (120594541778830) true = box21995_9_gram168_right := by decide +kernel

private def box21995_9_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram168_left.bind (run row21995Orientation.signs 17 0x738575327385753273857532738575327385753273857532a1b991b0b6907385b051))).map Grid.toRows)
private def box21995_9_gram169_run0 : Option (Grid 12) := box21995_9_gram169_run0Rows.map Grid.ofRows
private theorem box21995_9_gram169_run0_eq : (box21995_9_gram168_left.bind (run row21995Orientation.signs 17 0x738575327385753273857532738575327385753273857532a1b991b0b6907385b051)) = box21995_9_gram169_run0 := by decide +kernel

private theorem box21995_9_gram169_run : box21995_9_gram168_left.bind (run row21995Orientation.signs 17 0x738575327385753273857532738575327385753273857532a1b991b0b6907385b051) = box21995_9_gram169_run0 :=
  box21995_9_gram169_run0_eq

private def box21995_9_gram169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram169_run0 0 0 0 5 (180616047530427) false).map Grid.toRows)
private def box21995_9_gram169_left : Option (Grid 12) := box21995_9_gram169_leftRows.map Grid.ofRows
private theorem box21995_9_gram169_left_eq : splitChild? row21995Orientation.signs box21995_9_gram169_run0 0 0 0 5 (180616047530427) false = box21995_9_gram169_left := by decide +kernel

private def box21995_9_gram169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram169_run0 0 0 0 5 (180616047530427) true).map Grid.toRows)
private def box21995_9_gram169_right : Option (Grid 12) := box21995_9_gram169_rightRows.map Grid.ofRows
private theorem box21995_9_gram169_right_eq : splitChild? row21995Orientation.signs box21995_9_gram169_run0 0 0 0 5 (180616047530427) true = box21995_9_gram169_right := by decide +kernel

private def box21995_9_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram169_left.bind (run row21995Orientation.signs 32 0xb1a7a197b7a4a19471949174a16474919471b7419741a6b0b690b460946074ba97b8a097a087a8b261b260b27052b73275329781b690b460b7207120321097b8738598b3825380537053a0b260b2b73275327132b351b251b051325021505310))).map Grid.toRows)
private def box21995_9_gram170_run0 : Option (Grid 12) := box21995_9_gram170_run0Rows.map Grid.ofRows
private theorem box21995_9_gram170_run0_eq : (box21995_9_gram169_left.bind (run row21995Orientation.signs 32 0xb1a7a197b7a4a19471949174a16474919471b7419741a6b0b690b460946074ba97b8a097a087a8b261b260b27052b73275329781b690b460b7207120321097b8738598b3825380537053a0b260b2b73275327132b351b251b051325021505310)) = box21995_9_gram170_run0 := by decide +kernel

private def box21995_9_gram170_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram170_run0.bind (run row21995Orientation.signs 16 0xb1a7a197b7a4a19471949174a16474919471b7419741a6b0b690b460946074ba))).map Grid.toRows)
private def box21995_9_gram170_run32 : Option (Grid 12) := box21995_9_gram170_run32Rows.map Grid.ofRows
private theorem box21995_9_gram170_run32_eq : (box21995_9_gram170_run0.bind (run row21995Orientation.signs 16 0xb1a7a197b7a4a19471949174a16474919471b7419741a6b0b690b460946074ba)) = box21995_9_gram170_run32 := by decide +kernel

private theorem box21995_9_gram170_run : box21995_9_gram169_left.bind (run row21995Orientation.signs 48 0xb1a7a197b7a4a19471949174a16474919471b7419741a6b0b690b460946074ba97b8a097a087a8b261b260b27052b73275329781b690b460b7207120321097b8738598b3825380537053a0b260b2b73275327132b351b251b051325021505310) = box21995_9_gram170_run32 :=
  run_from_eq row21995Orientation.signs 32 16 0xb1a7a197b7a4a19471949174a16474919471b7419741a6b0b690b460946074ba97b8a097a087a8b261b260b27052b73275329781b690b460b7207120321097b8738598b3825380537053a0b260b2b73275327132b351b251b051325021505310 box21995_9_gram170_run0_eq (box21995_9_gram170_run32_eq)

def box21995_9_gram170 : Tree 12 := .close 48 0xb1a7a197b7a4a19471949174a16474919471b7419741a6b0b690b460946074ba97b8a097a087a8b261b260b27052b73275329781b690b460b7207120321097b8738598b3825380537053a0b260b2b73275327132b351b251b051325021505310
private theorem box21995_9_gram170_checked : box21995_9_gram170.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram169_left = true :=
  Tree.checkToFrom_close_eq box21995_9_gram170_run (by decide +kernel)

private def box21995_9_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram169_right.bind (run row21995Orientation.signs 32 0x8074706480b360b2764284b142b140b17691849174919781987184719741b641b34161b0b4a0b690b4609460b640b41074ba40baa097a08742968475437571949283845361b260b27491947154714351b7419741b690b460946074ba97b88253a8b260b2b732713254b1a09191b0b690b460b72071203210738598b380537053a0b260b27532b351b251b051325021505310))).map Grid.toRows)
private def box21995_9_gram171_run0 : Option (Grid 12) := box21995_9_gram171_run0Rows.map Grid.ofRows
private theorem box21995_9_gram171_run0_eq : (box21995_9_gram169_right.bind (run row21995Orientation.signs 32 0x8074706480b360b2764284b142b140b17691849174919781987184719741b641b34161b0b4a0b690b4609460b640b41074ba40baa097a08742968475437571949283845361b260b27491947154714351b7419741b690b460946074ba97b88253a8b260b2b732713254b1a09191b0b690b460b72071203210738598b380537053a0b260b27532b351b251b051325021505310)) = box21995_9_gram171_run0 := by decide +kernel

private def box21995_9_gram171_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram171_run0.bind (run row21995Orientation.signs 32 0x8074706480b360b2764284b142b140b17691849174919781987184719741b641b34161b0b4a0b690b4609460b640b41074ba40baa097a08742968475437571949283845361b260b27491947154714351b741))).map Grid.toRows)
private def box21995_9_gram171_run32 : Option (Grid 12) := box21995_9_gram171_run32Rows.map Grid.ofRows
private theorem box21995_9_gram171_run32_eq : (box21995_9_gram171_run0.bind (run row21995Orientation.signs 32 0x8074706480b360b2764284b142b140b17691849174919781987184719741b641b34161b0b4a0b690b4609460b640b41074ba40baa097a08742968475437571949283845361b260b27491947154714351b741)) = box21995_9_gram171_run32 := by decide +kernel

private def box21995_9_gram171_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram171_run32.bind (run row21995Orientation.signs 9 0x8074706480b360b2764284b142b140b17691))).map Grid.toRows)
private def box21995_9_gram171_run64 : Option (Grid 12) := box21995_9_gram171_run64Rows.map Grid.ofRows
private theorem box21995_9_gram171_run64_eq : (box21995_9_gram171_run32.bind (run row21995Orientation.signs 9 0x8074706480b360b2764284b142b140b17691)) = box21995_9_gram171_run64 := by decide +kernel

private theorem box21995_9_gram171_run : box21995_9_gram169_right.bind (run row21995Orientation.signs 73 0x8074706480b360b2764284b142b140b17691849174919781987184719741b641b34161b0b4a0b690b4609460b640b41074ba40baa097a08742968475437571949283845361b260b27491947154714351b7419741b690b460946074ba97b88253a8b260b2b732713254b1a09191b0b690b460b72071203210738598b380537053a0b260b27532b351b251b051325021505310) = box21995_9_gram171_run64 :=
  run_from_eq row21995Orientation.signs 32 41 0x8074706480b360b2764284b142b140b17691849174919781987184719741b641b34161b0b4a0b690b4609460b640b41074ba40baa097a08742968475437571949283845361b260b27491947154714351b7419741b690b460946074ba97b88253a8b260b2b732713254b1a09191b0b690b460b72071203210738598b380537053a0b260b27532b351b251b051325021505310 box21995_9_gram171_run0_eq (run_from_eq row21995Orientation.signs 32 9 0x8074706480b360b2764284b142b140b17691849174919781987184719741b641b34161b0b4a0b690b4609460b640b41074ba40baa097a08742968475437571949283845361b260b27491947154714351b741 box21995_9_gram171_run32_eq (box21995_9_gram171_run64_eq))

def box21995_9_gram171 : Tree 12 := .close 73 0x8074706480b360b2764284b142b140b17691849174919781987184719741b641b34161b0b4a0b690b4609460b640b41074ba40baa097a08742968475437571949283845361b260b27491947154714351b7419741b690b460946074ba97b88253a8b260b2b732713254b1a09191b0b690b460b72071203210738598b380537053a0b260b27532b351b251b051325021505310
private theorem box21995_9_gram171_checked : box21995_9_gram171.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram169_right = true :=
  Tree.checkToFrom_close_eq box21995_9_gram171_run (by decide +kernel)

def box21995_9_gram169 : Tree 12 := .split 17 0x738575327385753273857532738575327385753273857532a1b991b0b6907385b051 0 5 (180616047530427) box21995_9_gram170 box21995_9_gram171
private theorem box21995_9_gram169_checked : box21995_9_gram169.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram168_left = true :=
  Tree.checkToFrom_split_eq box21995_9_gram169_run box21995_9_gram169_left_eq box21995_9_gram169_right_eq box21995_9_gram170_checked box21995_9_gram171_checked

private def box21995_9_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram168_right.bind (run row21995Orientation.signs 17 0xb690b460738560b27532b6907385b25360b27532b690b3107385b253b351b251b051))).map Grid.toRows)
private def box21995_9_gram172_run0 : Option (Grid 12) := box21995_9_gram172_run0Rows.map Grid.ofRows
private theorem box21995_9_gram172_run0_eq : (box21995_9_gram168_right.bind (run row21995Orientation.signs 17 0xb690b460738560b27532b6907385b25360b27532b690b3107385b253b351b251b051)) = box21995_9_gram172_run0 := by decide +kernel

private theorem box21995_9_gram172_run : box21995_9_gram168_right.bind (run row21995Orientation.signs 17 0xb690b460738560b27532b6907385b25360b27532b690b3107385b253b351b251b051) = box21995_9_gram172_run0 :=
  box21995_9_gram172_run0_eq

private def box21995_9_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram172_run0 0 0 0 5 (180616047530427) false).map Grid.toRows)
private def box21995_9_gram172_left : Option (Grid 12) := box21995_9_gram172_leftRows.map Grid.ofRows
private theorem box21995_9_gram172_left_eq : splitChild? row21995Orientation.signs box21995_9_gram172_run0 0 0 0 5 (180616047530427) false = box21995_9_gram172_left := by decide +kernel

private def box21995_9_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram172_run0 0 0 0 5 (180616047530427) true).map Grid.toRows)
private def box21995_9_gram172_right : Option (Grid 12) := box21995_9_gram172_rightRows.map Grid.ofRows
private theorem box21995_9_gram172_right_eq : splitChild? row21995Orientation.signs box21995_9_gram172_run0 0 0 0 5 (180616047530427) true = box21995_9_gram172_right := by decide +kernel

private def box21995_9_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram172_left.bind (run row21995Orientation.signs 32 0x978198719741946074ba719460b2b73240919781947191b0b690b46094607120321074ba97b8738598b38153705360b2b73275327132b351b251b051325021505310))).map Grid.toRows)
private def box21995_9_gram173_run0 : Option (Grid 12) := box21995_9_gram173_run0Rows.map Grid.ofRows
private theorem box21995_9_gram173_run0_eq : (box21995_9_gram172_left.bind (run row21995Orientation.signs 32 0x978198719741946074ba719460b2b73240919781947191b0b690b46094607120321074ba97b8738598b38153705360b2b73275327132b351b251b051325021505310)) = box21995_9_gram173_run0 := by decide +kernel

private def box21995_9_gram173_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram173_run0.bind (run row21995Orientation.signs 1 0x9781))).map Grid.toRows)
private def box21995_9_gram173_run32 : Option (Grid 12) := box21995_9_gram173_run32Rows.map Grid.ofRows
private theorem box21995_9_gram173_run32_eq : (box21995_9_gram173_run0.bind (run row21995Orientation.signs 1 0x9781)) = box21995_9_gram173_run32 := by decide +kernel

private theorem box21995_9_gram173_run : box21995_9_gram172_left.bind (run row21995Orientation.signs 33 0x978198719741946074ba719460b2b73240919781947191b0b690b46094607120321074ba97b8738598b38153705360b2b73275327132b351b251b051325021505310) = box21995_9_gram173_run32 :=
  run_from_eq row21995Orientation.signs 32 1 0x978198719741946074ba719460b2b73240919781947191b0b690b46094607120321074ba97b8738598b38153705360b2b73275327132b351b251b051325021505310 box21995_9_gram173_run0_eq (box21995_9_gram173_run32_eq)

def box21995_9_gram173 : Tree 12 := .close 33 0x978198719741946074ba719460b2b73240919781947191b0b690b46094607120321074ba97b8738598b38153705360b2b73275327132b351b251b051325021505310
private theorem box21995_9_gram173_checked : box21995_9_gram173.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram172_left = true :=
  Tree.checkToFrom_close_eq box21995_9_gram173_run (by decide +kernel)

private def box21995_9_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram172_right.bind (run row21995Orientation.signs 32 0xa194a1749174716476917491978194719741946074baa197719461b260b2b73240919781974191b061b0b690b46094607120321074ba97b8738598b3705360b2b73275327132b351b251b051325021505310))).map Grid.toRows)
private def box21995_9_gram174_run0 : Option (Grid 12) := box21995_9_gram174_run0Rows.map Grid.ofRows
private theorem box21995_9_gram174_run0_eq : (box21995_9_gram172_right.bind (run row21995Orientation.signs 32 0xa194a1749174716476917491978194719741946074baa197719461b260b2b73240919781974191b061b0b690b46094607120321074ba97b8738598b3705360b2b73275327132b351b251b051325021505310)) = box21995_9_gram174_run0 := by decide +kernel

private def box21995_9_gram174_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram174_run0.bind (run row21995Orientation.signs 9 0xa194a1749174716476917491978194719741))).map Grid.toRows)
private def box21995_9_gram174_run32 : Option (Grid 12) := box21995_9_gram174_run32Rows.map Grid.ofRows
private theorem box21995_9_gram174_run32_eq : (box21995_9_gram174_run0.bind (run row21995Orientation.signs 9 0xa194a1749174716476917491978194719741)) = box21995_9_gram174_run32 := by decide +kernel

private theorem box21995_9_gram174_run : box21995_9_gram172_right.bind (run row21995Orientation.signs 41 0xa194a1749174716476917491978194719741946074baa197719461b260b2b73240919781974191b061b0b690b46094607120321074ba97b8738598b3705360b2b73275327132b351b251b051325021505310) = box21995_9_gram174_run32 :=
  run_from_eq row21995Orientation.signs 32 9 0xa194a1749174716476917491978194719741946074baa197719461b260b2b73240919781974191b061b0b690b46094607120321074ba97b8738598b3705360b2b73275327132b351b251b051325021505310 box21995_9_gram174_run0_eq (box21995_9_gram174_run32_eq)

def box21995_9_gram174 : Tree 12 := .close 41 0xa194a1749174716476917491978194719741946074baa197719461b260b2b73240919781974191b061b0b690b46094607120321074ba97b8738598b3705360b2b73275327132b351b251b051325021505310
private theorem box21995_9_gram174_checked : box21995_9_gram174.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram172_right = true :=
  Tree.checkToFrom_close_eq box21995_9_gram174_run (by decide +kernel)

def box21995_9_gram172 : Tree 12 := .split 17 0xb690b460738560b27532b6907385b25360b27532b690b3107385b253b351b251b051 0 5 (180616047530427) box21995_9_gram173 box21995_9_gram174
private theorem box21995_9_gram172_checked : box21995_9_gram172.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram168_right = true :=
  Tree.checkToFrom_split_eq box21995_9_gram172_run box21995_9_gram172_left_eq box21995_9_gram172_right_eq box21995_9_gram173_checked box21995_9_gram174_checked

def box21995_9_gram168 : Tree 12 := .split 3 0x321021505310 1 11 (120594541778830) box21995_9_gram169 box21995_9_gram172
private theorem box21995_9_gram168_checked : box21995_9_gram168.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram164_right = true :=
  Tree.checkToFrom_split_eq box21995_9_gram168_run box21995_9_gram168_left_eq box21995_9_gram168_right_eq box21995_9_gram169_checked box21995_9_gram172_checked

def box21995_9_gram164 : Tree 12 := .split 0 0x0 0 5 (175242808594945) box21995_9_gram165 box21995_9_gram168
private theorem box21995_9_gram164_checked : box21995_9_gram164.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram163_left = true :=
  Tree.checkToFrom_split_eq box21995_9_gram164_run box21995_9_gram164_left_eq box21995_9_gram164_right_eq box21995_9_gram165_checked box21995_9_gram168_checked

private def box21995_9_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram163_right.bind (run row21995Orientation.signs 4 0xa1b991b0b690b051))).map Grid.toRows)
private def box21995_9_gram175_run0 : Option (Grid 12) := box21995_9_gram175_run0Rows.map Grid.ofRows
private theorem box21995_9_gram175_run0_eq : (box21995_9_gram163_right.bind (run row21995Orientation.signs 4 0xa1b991b0b690b051)) = box21995_9_gram175_run0 := by decide +kernel

private theorem box21995_9_gram175_run : box21995_9_gram163_right.bind (run row21995Orientation.signs 4 0xa1b991b0b690b051) = box21995_9_gram175_run0 :=
  box21995_9_gram175_run0_eq

private def box21995_9_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram175_run0 0 0 0 5 (175242808594945) false).map Grid.toRows)
private def box21995_9_gram175_left : Option (Grid 12) := box21995_9_gram175_leftRows.map Grid.ofRows
private theorem box21995_9_gram175_left_eq : splitChild? row21995Orientation.signs box21995_9_gram175_run0 0 0 0 5 (175242808594945) false = box21995_9_gram175_left := by decide +kernel

private def box21995_9_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram175_run0 0 0 0 5 (175242808594945) true).map Grid.toRows)
private def box21995_9_gram175_right : Option (Grid 12) := box21995_9_gram175_rightRows.map Grid.ofRows
private theorem box21995_9_gram175_right_eq : splitChild? row21995Orientation.signs box21995_9_gram175_run0 0 0 0 5 (175242808594945) true = box21995_9_gram175_right := by decide +kernel

private def box21995_9_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram175_left.bind (run row21995Orientation.signs 32 0x4021214021304210321040baa0974296a0947094a0644091978194719741a6b0b4609460712074baa097719460b2b73274919781b251b321b690b4609460213071209210321074ba97b8a087738598b3b253705360b2b73275327132a891a091b251b32191b0b690b4909460213032107385b2538053a0b260b2753290b1b351b251b051325021505310))).map Grid.toRows)
private def box21995_9_gram176_run0 : Option (Grid 12) := box21995_9_gram176_run0Rows.map Grid.ofRows
private theorem box21995_9_gram176_run0_eq : (box21995_9_gram175_left.bind (run row21995Orientation.signs 32 0x4021214021304210321040baa0974296a0947094a0644091978194719741a6b0b4609460712074baa097719460b2b73274919781b251b321b690b4609460213071209210321074ba97b8a087738598b3b253705360b2b73275327132a891a091b251b32191b0b690b4909460213032107385b2538053a0b260b2753290b1b351b251b051325021505310)) = box21995_9_gram176_run0 := by decide +kernel

private def box21995_9_gram176_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram176_run0.bind (run row21995Orientation.signs 32 0x4021214021304210321040baa0974296a0947094a0644091978194719741a6b0b4609460712074baa097719460b2b73274919781b251b321b690b4609460213071209210321074ba97b8))).map Grid.toRows)
private def box21995_9_gram176_run32 : Option (Grid 12) := box21995_9_gram176_run32Rows.map Grid.ofRows
private theorem box21995_9_gram176_run32_eq : (box21995_9_gram176_run0.bind (run row21995Orientation.signs 32 0x4021214021304210321040baa0974296a0947094a0644091978194719741a6b0b4609460712074baa097719460b2b73274919781b251b321b690b4609460213071209210321074ba97b8)) = box21995_9_gram176_run32 := by decide +kernel

private def box21995_9_gram176_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram176_run32.bind (run row21995Orientation.signs 5 0x40212140213042103210))).map Grid.toRows)
private def box21995_9_gram176_run64 : Option (Grid 12) := box21995_9_gram176_run64Rows.map Grid.ofRows
private theorem box21995_9_gram176_run64_eq : (box21995_9_gram176_run32.bind (run row21995Orientation.signs 5 0x40212140213042103210)) = box21995_9_gram176_run64 := by decide +kernel

private theorem box21995_9_gram176_run : box21995_9_gram175_left.bind (run row21995Orientation.signs 69 0x4021214021304210321040baa0974296a0947094a0644091978194719741a6b0b4609460712074baa097719460b2b73274919781b251b321b690b4609460213071209210321074ba97b8a087738598b3b253705360b2b73275327132a891a091b251b32191b0b690b4909460213032107385b2538053a0b260b2753290b1b351b251b051325021505310) = box21995_9_gram176_run64 :=
  run_from_eq row21995Orientation.signs 32 37 0x4021214021304210321040baa0974296a0947094a0644091978194719741a6b0b4609460712074baa097719460b2b73274919781b251b321b690b4609460213071209210321074ba97b8a087738598b3b253705360b2b73275327132a891a091b251b32191b0b690b4909460213032107385b2538053a0b260b2753290b1b351b251b051325021505310 box21995_9_gram176_run0_eq (run_from_eq row21995Orientation.signs 32 5 0x4021214021304210321040baa0974296a0947094a0644091978194719741a6b0b4609460712074baa097719460b2b73274919781b251b321b690b4609460213071209210321074ba97b8 box21995_9_gram176_run32_eq (box21995_9_gram176_run64_eq))

def box21995_9_gram176 : Tree 12 := .close 69 0x4021214021304210321040baa0974296a0947094a0644091978194719741a6b0b4609460712074baa097719460b2b73274919781b251b321b690b4609460213071209210321074ba97b8a087738598b3b253705360b2b73275327132a891a091b251b32191b0b690b4909460213032107385b2538053a0b260b2753290b1b351b251b051325021505310
private theorem box21995_9_gram176_checked : box21995_9_gram176.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram175_left = true :=
  Tree.checkToFrom_close_eq box21995_9_gram176_run (by decide +kernel)

private def box21995_9_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram175_right.bind (run row21995Orientation.signs 19 0xb690738560b27532b6907385a0b260b27532712032107385b2537053b351b051325021505310))).map Grid.toRows)
private def box21995_9_gram177_run0 : Option (Grid 12) := box21995_9_gram177_run0Rows.map Grid.ofRows
private theorem box21995_9_gram177_run0_eq : (box21995_9_gram175_right.bind (run row21995Orientation.signs 19 0xb690738560b27532b6907385a0b260b27532712032107385b2537053b351b051325021505310)) = box21995_9_gram177_run0 := by decide +kernel

private theorem box21995_9_gram177_run : box21995_9_gram175_right.bind (run row21995Orientation.signs 19 0xb690738560b27532b6907385a0b260b27532712032107385b2537053b351b051325021505310) = box21995_9_gram177_run0 :=
  box21995_9_gram177_run0_eq

private def box21995_9_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram177_run0 0 0 1 11 (132038910592585) false).map Grid.toRows)
private def box21995_9_gram177_left : Option (Grid 12) := box21995_9_gram177_leftRows.map Grid.ofRows
private theorem box21995_9_gram177_left_eq : splitChild? row21995Orientation.signs box21995_9_gram177_run0 0 0 1 11 (132038910592585) false = box21995_9_gram177_left := by decide +kernel

private def box21995_9_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_9_gram177_run0 0 0 1 11 (132038910592585) true).map Grid.toRows)
private def box21995_9_gram177_right : Option (Grid 12) := box21995_9_gram177_rightRows.map Grid.ofRows
private theorem box21995_9_gram177_right_eq : splitChild? row21995Orientation.signs box21995_9_gram177_run0 0 0 1 11 (132038910592585) true = box21995_9_gram177_right := by decide +kernel

private def box21995_9_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram177_left.bind (run row21995Orientation.signs 32 0xa27676a4a674a2647462764242b1769197819761a6b0b4a0b690b46074ba71baa0974296a1b4a0b4b7a461a4a0649283b25360727642b73242b17691749170919781947182719741b341a6b043b061b0b4a0b46074baa197a0977194a0917091978194719741b690b460946074ba719460b2b7329781b690b460946074ba7385719460b2b7327532b690b460946074ba97b8738598b3b25360b2b732753291b0b690b460b720b3107385b25360b2753290b1b351b251b051))).map Grid.toRows)
private def box21995_9_gram178_run0 : Option (Grid 12) := box21995_9_gram178_run0Rows.map Grid.ofRows
private theorem box21995_9_gram178_run0_eq : (box21995_9_gram177_left.bind (run row21995Orientation.signs 32 0xa27676a4a674a2647462764242b1769197819761a6b0b4a0b690b46074ba71baa0974296a1b4a0b4b7a461a4a0649283b25360727642b73242b17691749170919781947182719741b341a6b043b061b0b4a0b46074baa197a0977194a0917091978194719741b690b460946074ba719460b2b7329781b690b460946074ba7385719460b2b7327532b690b460946074ba97b8738598b3b25360b2b732753291b0b690b460b720b3107385b25360b2753290b1b351b251b051)) = box21995_9_gram178_run0 := by decide +kernel

private def box21995_9_gram178_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram178_run0.bind (run row21995Orientation.signs 32 0xa27676a4a674a2647462764242b1769197819761a6b0b4a0b690b46074ba71baa0974296a1b4a0b4b7a461a4a0649283b25360727642b73242b17691749170919781947182719741b341a6b043b061b0b4a0b46074baa197a0977194a0917091978194719741b690b460946074ba719460b2b7329781b690))).map Grid.toRows)
private def box21995_9_gram178_run32 : Option (Grid 12) := box21995_9_gram178_run32Rows.map Grid.ofRows
private theorem box21995_9_gram178_run32_eq : (box21995_9_gram178_run0.bind (run row21995Orientation.signs 32 0xa27676a4a674a2647462764242b1769197819761a6b0b4a0b690b46074ba71baa0974296a1b4a0b4b7a461a4a0649283b25360727642b73242b17691749170919781947182719741b341a6b043b061b0b4a0b46074baa197a0977194a0917091978194719741b690b460946074ba719460b2b7329781b690)) = box21995_9_gram178_run32 := by decide +kernel

private def box21995_9_gram178_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram178_run32.bind (run row21995Orientation.signs 28 0xa27676a4a674a2647462764242b1769197819761a6b0b4a0b690b46074ba71baa0974296a1b4a0b4b7a461a4a0649283b25360727642b732))).map Grid.toRows)
private def box21995_9_gram178_run64 : Option (Grid 12) := box21995_9_gram178_run64Rows.map Grid.ofRows
private theorem box21995_9_gram178_run64_eq : (box21995_9_gram178_run32.bind (run row21995Orientation.signs 28 0xa27676a4a674a2647462764242b1769197819761a6b0b4a0b690b46074ba71baa0974296a1b4a0b4b7a461a4a0649283b25360727642b732)) = box21995_9_gram178_run64 := by decide +kernel

private theorem box21995_9_gram178_run : box21995_9_gram177_left.bind (run row21995Orientation.signs 92 0xa27676a4a674a2647462764242b1769197819761a6b0b4a0b690b46074ba71baa0974296a1b4a0b4b7a461a4a0649283b25360727642b73242b17691749170919781947182719741b341a6b043b061b0b4a0b46074baa197a0977194a0917091978194719741b690b460946074ba719460b2b7329781b690b460946074ba7385719460b2b7327532b690b460946074ba97b8738598b3b25360b2b732753291b0b690b460b720b3107385b25360b2753290b1b351b251b051) = box21995_9_gram178_run64 :=
  run_from_eq row21995Orientation.signs 32 60 0xa27676a4a674a2647462764242b1769197819761a6b0b4a0b690b46074ba71baa0974296a1b4a0b4b7a461a4a0649283b25360727642b73242b17691749170919781947182719741b341a6b043b061b0b4a0b46074baa197a0977194a0917091978194719741b690b460946074ba719460b2b7329781b690b460946074ba7385719460b2b7327532b690b460946074ba97b8738598b3b25360b2b732753291b0b690b460b720b3107385b25360b2753290b1b351b251b051 box21995_9_gram178_run0_eq (run_from_eq row21995Orientation.signs 32 28 0xa27676a4a674a2647462764242b1769197819761a6b0b4a0b690b46074ba71baa0974296a1b4a0b4b7a461a4a0649283b25360727642b73242b17691749170919781947182719741b341a6b043b061b0b4a0b46074baa197a0977194a0917091978194719741b690b460946074ba719460b2b7329781b690 box21995_9_gram178_run32_eq (box21995_9_gram178_run64_eq))

def box21995_9_gram178 : Tree 12 := .close 92 0xa27676a4a674a2647462764242b1769197819761a6b0b4a0b690b46074ba71baa0974296a1b4a0b4b7a461a4a0649283b25360727642b73242b17691749170919781947182719741b341a6b043b061b0b4a0b46074baa197a0977194a0917091978194719741b690b460946074ba719460b2b7329781b690b460946074ba7385719460b2b7327532b690b460946074ba97b8738598b3b25360b2b732753291b0b690b460b720b3107385b25360b2753290b1b351b251b051
private theorem box21995_9_gram178_checked : box21995_9_gram178.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram177_left = true :=
  Tree.checkToFrom_close_eq box21995_9_gram178_run (by decide +kernel)

private def box21995_9_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram177_right.bind (run row21995Orientation.signs 32 0x71a4a194a1749174749197819471946074ba97b8719460b2b7324091b690b460946074baa1b997b8738598b3b25360b2b732753291b0b690b460b720b310b25360b290b1b351b051))).map Grid.toRows)
private def box21995_9_gram179_run0 : Option (Grid 12) := box21995_9_gram179_run0Rows.map Grid.ofRows
private theorem box21995_9_gram179_run0_eq : (box21995_9_gram177_right.bind (run row21995Orientation.signs 32 0x71a4a194a1749174749197819471946074ba97b8719460b2b7324091b690b460946074baa1b997b8738598b3b25360b2b732753291b0b690b460b720b310b25360b290b1b351b051)) = box21995_9_gram179_run0 := by decide +kernel

private def box21995_9_gram179_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_9_gram179_run0.bind (run row21995Orientation.signs 4 0x71a4a194a1749174))).map Grid.toRows)
private def box21995_9_gram179_run32 : Option (Grid 12) := box21995_9_gram179_run32Rows.map Grid.ofRows
private theorem box21995_9_gram179_run32_eq : (box21995_9_gram179_run0.bind (run row21995Orientation.signs 4 0x71a4a194a1749174)) = box21995_9_gram179_run32 := by decide +kernel

private theorem box21995_9_gram179_run : box21995_9_gram177_right.bind (run row21995Orientation.signs 36 0x71a4a194a1749174749197819471946074ba97b8719460b2b7324091b690b460946074baa1b997b8738598b3b25360b2b732753291b0b690b460b720b310b25360b290b1b351b051) = box21995_9_gram179_run32 :=
  run_from_eq row21995Orientation.signs 32 4 0x71a4a194a1749174749197819471946074ba97b8719460b2b7324091b690b460946074baa1b997b8738598b3b25360b2b732753291b0b690b460b720b310b25360b290b1b351b051 box21995_9_gram179_run0_eq (box21995_9_gram179_run32_eq)

def box21995_9_gram179 : Tree 12 := .close 36 0x71a4a194a1749174749197819471946074ba97b8719460b2b7324091b690b460946074baa1b997b8738598b3b25360b2b732753291b0b690b460b720b310b25360b290b1b351b051
private theorem box21995_9_gram179_checked : box21995_9_gram179.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram177_right = true :=
  Tree.checkToFrom_close_eq box21995_9_gram179_run (by decide +kernel)

def box21995_9_gram177 : Tree 12 := .split 19 0xb690738560b27532b6907385a0b260b27532712032107385b2537053b351b051325021505310 1 11 (132038910592585) box21995_9_gram178 box21995_9_gram179
private theorem box21995_9_gram177_checked : box21995_9_gram177.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram175_right = true :=
  Tree.checkToFrom_split_eq box21995_9_gram177_run box21995_9_gram177_left_eq box21995_9_gram177_right_eq box21995_9_gram178_checked box21995_9_gram179_checked

def box21995_9_gram175 : Tree 12 := .split 4 0xa1b991b0b690b051 0 5 (175242808594945) box21995_9_gram176 box21995_9_gram177
private theorem box21995_9_gram175_checked : box21995_9_gram175.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram163_right = true :=
  Tree.checkToFrom_split_eq box21995_9_gram175_run box21995_9_gram175_left_eq box21995_9_gram175_right_eq box21995_9_gram176_checked box21995_9_gram177_checked

def box21995_9_gram163 : Tree 12 := .split 8 0x21303210213032107385703221505310 1 11 (126316726185708) box21995_9_gram164 box21995_9_gram175
theorem box21995_9_gram163_checked : box21995_9_gram163.checkToFrom row21995Orientation.signs (fun _ => false) box21995_9_gram162_left = true :=
  Tree.checkToFrom_split_eq box21995_9_gram163_run box21995_9_gram163_left_eq box21995_9_gram163_right_eq box21995_9_gram164_checked box21995_9_gram175_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
