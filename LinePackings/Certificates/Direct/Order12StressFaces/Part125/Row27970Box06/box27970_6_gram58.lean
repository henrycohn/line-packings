module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box06.Bounds

/-! # Gram checks for row 27970 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27970_6_gram58_run : box27970_6_gram46_right.bind (run row27970Orientation.signs 0 0x0) = box27970_6_gram46_right :=
  run_from_zero row27970Orientation.signs 0 box27970_6_gram46_right

private def box27970_6_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_6_gram46_right 0 0 3 11 (-89930292986378) false).map Grid.toRows)
private def box27970_6_gram58_left : Option (Grid 12) := box27970_6_gram58_leftRows.map Grid.ofRows
private theorem box27970_6_gram58_left_eq : splitChild? row27970Orientation.signs box27970_6_gram46_right 0 0 3 11 (-89930292986378) false = box27970_6_gram58_left := by decide +kernel

private def box27970_6_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_6_gram46_right 0 0 3 11 (-89930292986378) true).map Grid.toRows)
private def box27970_6_gram58_right : Option (Grid 12) := box27970_6_gram58_rightRows.map Grid.ofRows
private theorem box27970_6_gram58_right_eq : splitChild? row27970Orientation.signs box27970_6_gram46_right 0 0 3 11 (-89930292986378) true = box27970_6_gram58_right := by decide +kernel

private theorem box27970_6_gram59_run : box27970_6_gram58_left.bind (run row27970Orientation.signs 0 0x0) = box27970_6_gram58_left :=
  run_from_zero row27970Orientation.signs 0 box27970_6_gram58_left

private def box27970_6_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_6_gram58_left 0 0 1 11 (89815473589112) false).map Grid.toRows)
private def box27970_6_gram59_left : Option (Grid 12) := box27970_6_gram59_leftRows.map Grid.ofRows
private theorem box27970_6_gram59_left_eq : splitChild? row27970Orientation.signs box27970_6_gram58_left 0 0 1 11 (89815473589112) false = box27970_6_gram59_left := by decide +kernel

private def box27970_6_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_6_gram58_left 0 0 1 11 (89815473589112) true).map Grid.toRows)
private def box27970_6_gram59_right : Option (Grid 12) := box27970_6_gram59_rightRows.map Grid.ofRows
private theorem box27970_6_gram59_right_eq : splitChild? row27970Orientation.signs box27970_6_gram58_left 0 0 1 11 (89815473589112) true = box27970_6_gram59_right := by decide +kernel

private def box27970_6_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_6_gram59_left.bind (run row27970Orientation.signs 8 0x75b471b4b274b78143b871b4b781b451))).map Grid.toRows)
private def box27970_6_gram60_run0 : Option (Grid 12) := box27970_6_gram60_run0Rows.map Grid.ofRows
private theorem box27970_6_gram60_run0_eq : (box27970_6_gram59_left.bind (run row27970Orientation.signs 8 0x75b471b4b274b78143b871b4b781b451)) = box27970_6_gram60_run0 := by decide +kernel

private theorem box27970_6_gram60_run : box27970_6_gram59_left.bind (run row27970Orientation.signs 8 0x75b471b4b274b78143b871b4b781b451) = box27970_6_gram60_run0 :=
  box27970_6_gram60_run0_eq

private def box27970_6_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_6_gram60_run0 0 0 3 11 (-101574657136445) false).map Grid.toRows)
private def box27970_6_gram60_left : Option (Grid 12) := box27970_6_gram60_leftRows.map Grid.ofRows
private theorem box27970_6_gram60_left_eq : splitChild? row27970Orientation.signs box27970_6_gram60_run0 0 0 3 11 (-101574657136445) false = box27970_6_gram60_left := by decide +kernel

private def box27970_6_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_6_gram60_run0 0 0 3 11 (-101574657136445) true).map Grid.toRows)
private def box27970_6_gram60_right : Option (Grid 12) := box27970_6_gram60_rightRows.map Grid.ofRows
private theorem box27970_6_gram60_right_eq : splitChild? row27970Orientation.signs box27970_6_gram60_run0 0 0 3 11 (-101574657136445) true = box27970_6_gram60_right := by decide +kernel

private def box27970_6_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_6_gram60_left.bind (run row27970Orientation.signs 4 0xb083809198b391b3))).map Grid.toRows)
private def box27970_6_gram61_run0 : Option (Grid 12) := box27970_6_gram61_run0Rows.map Grid.ofRows
private theorem box27970_6_gram61_run0_eq : (box27970_6_gram60_left.bind (run row27970Orientation.signs 4 0xb083809198b391b3)) = box27970_6_gram61_run0 := by decide +kernel

private theorem box27970_6_gram61_run : box27970_6_gram60_left.bind (run row27970Orientation.signs 4 0xb083809198b391b3) = box27970_6_gram61_run0 :=
  box27970_6_gram61_run0_eq

private def box27970_6_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_6_gram61_run0 0 0 1 11 (78190246005256) false).map Grid.toRows)
private def box27970_6_gram61_left : Option (Grid 12) := box27970_6_gram61_leftRows.map Grid.ofRows
private theorem box27970_6_gram61_left_eq : splitChild? row27970Orientation.signs box27970_6_gram61_run0 0 0 1 11 (78190246005256) false = box27970_6_gram61_left := by decide +kernel

private def box27970_6_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_6_gram61_run0 0 0 1 11 (78190246005256) true).map Grid.toRows)
private def box27970_6_gram61_right : Option (Grid 12) := box27970_6_gram61_rightRows.map Grid.ofRows
private theorem box27970_6_gram61_right_eq : splitChild? row27970Orientation.signs box27970_6_gram61_run0 0 0 1 11 (78190246005256) true = box27970_6_gram61_right := by decide +kernel

private def box27970_6_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_6_gram61_left.bind (run row27970Orientation.signs 29 0xa862a85282b152b1b281a281827152b021b0a8b9b2a671b4ba53a253ba43a14385b1b78152b0a395b27495b381b353b143b152b150b1b451b031))).map Grid.toRows)
private def box27970_6_gram62_run0 : Option (Grid 12) := box27970_6_gram62_run0Rows.map Grid.ofRows
private theorem box27970_6_gram62_run0_eq : (box27970_6_gram61_left.bind (run row27970Orientation.signs 29 0xa862a85282b152b1b281a281827152b021b0a8b9b2a671b4ba53a253ba43a14385b1b78152b0a395b27495b381b353b143b152b150b1b451b031)) = box27970_6_gram62_run0 := by decide +kernel

private theorem box27970_6_gram62_run : box27970_6_gram61_left.bind (run row27970Orientation.signs 29 0xa862a85282b152b1b281a281827152b021b0a8b9b2a671b4ba53a253ba43a14385b1b78152b0a395b27495b381b353b143b152b150b1b451b031) = box27970_6_gram62_run0 :=
  box27970_6_gram62_run0_eq

def box27970_6_gram62 : Tree 12 := .close 29 0xa862a85282b152b1b281a281827152b021b0a8b9b2a671b4ba53a253ba43a14385b1b78152b0a395b27495b381b353b143b152b150b1b451b031
private theorem box27970_6_gram62_checked : box27970_6_gram62.checkToFrom row27970Orientation.signs (fun _ => false) box27970_6_gram61_left = true :=
  Tree.checkToFrom_close_eq box27970_6_gram62_run (by decide +kernel)

private def box27970_6_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_6_gram61_right.bind (run row27970Orientation.signs 32 0x312032b92197b2a692a597a4527442b19281827194b0a2b042b021b094a0ba90529097b8b2a692a692b49083a253a06252b194b052b042b021b0a74060b9b2a680b49083ba53a253a05370b150b140b1b781b031a39571b480b495b396835273b053b7415341403163b973b875b463b491b384b143b152b150b1b781b451b031))).map Grid.toRows)
private def box27970_6_gram63_run0 : Option (Grid 12) := box27970_6_gram63_run0Rows.map Grid.ofRows
private theorem box27970_6_gram63_run0_eq : (box27970_6_gram61_right.bind (run row27970Orientation.signs 32 0x312032b92197b2a692a597a4527442b19281827194b0a2b042b021b094a0ba90529097b8b2a692a692b49083a253a06252b194b052b042b021b0a74060b9b2a680b49083ba53a253a05370b150b140b1b781b031a39571b480b495b396835273b053b7415341403163b973b875b463b491b384b143b152b150b1b781b451b031)) = box27970_6_gram63_run0 := by decide +kernel

private def box27970_6_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_6_gram63_run0.bind (run row27970Orientation.signs 32 0x312032b92197b2a692a597a4527442b19281827194b0a2b042b021b094a0ba90529097b8b2a692a692b49083a253a06252b194b052b042b021b0a74060b9b2a6))).map Grid.toRows)
private def box27970_6_gram63_run32 : Option (Grid 12) := box27970_6_gram63_run32Rows.map Grid.ofRows
private theorem box27970_6_gram63_run32_eq : (box27970_6_gram63_run0.bind (run row27970Orientation.signs 32 0x312032b92197b2a692a597a4527442b19281827194b0a2b042b021b094a0ba90529097b8b2a692a692b49083a253a06252b194b052b042b021b0a74060b9b2a6)) = box27970_6_gram63_run32 := by decide +kernel

private theorem box27970_6_gram63_run : box27970_6_gram61_right.bind (run row27970Orientation.signs 64 0x312032b92197b2a692a597a4527442b19281827194b0a2b042b021b094a0ba90529097b8b2a692a692b49083a253a06252b194b052b042b021b0a74060b9b2a680b49083ba53a253a05370b150b140b1b781b031a39571b480b495b396835273b053b7415341403163b973b875b463b491b384b143b152b150b1b781b451b031) = box27970_6_gram63_run32 :=
  run_from_eq row27970Orientation.signs 32 32 0x312032b92197b2a692a597a4527442b19281827194b0a2b042b021b094a0ba90529097b8b2a692a692b49083a253a06252b194b052b042b021b0a74060b9b2a680b49083ba53a253a05370b150b140b1b781b031a39571b480b495b396835273b053b7415341403163b973b875b463b491b384b143b152b150b1b781b451b031 box27970_6_gram63_run0_eq (box27970_6_gram63_run32_eq)

def box27970_6_gram63 : Tree 12 := .close 64 0x312032b92197b2a692a597a4527442b19281827194b0a2b042b021b094a0ba90529097b8b2a692a692b49083a253a06252b194b052b042b021b0a74060b9b2a680b49083ba53a253a05370b150b140b1b781b031a39571b480b495b396835273b053b7415341403163b973b875b463b491b384b143b152b150b1b781b451b031
private theorem box27970_6_gram63_checked : box27970_6_gram63.checkToFrom row27970Orientation.signs (fun _ => false) box27970_6_gram61_right = true :=
  Tree.checkToFrom_close_eq box27970_6_gram63_run (by decide +kernel)

def box27970_6_gram61 : Tree 12 := .split 4 0xb083809198b391b3 1 11 (78190246005256) box27970_6_gram62 box27970_6_gram63
private theorem box27970_6_gram61_checked : box27970_6_gram61.checkToFrom row27970Orientation.signs (fun _ => false) box27970_6_gram60_left = true :=
  Tree.checkToFrom_split_eq box27970_6_gram61_run box27970_6_gram61_left_eq box27970_6_gram61_right_eq box27970_6_gram62_checked box27970_6_gram63_checked

private def box27970_6_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_6_gram60_right.bind (run row27970Orientation.signs 32 0xa05450a3a053a0b2ba92a582ba62a862a06282b152b1b281928182712130321032b9a2b692b6b2a6a25352b1b2819281827152b021b03210b2a6a25352b152b021b03210b2a6a25352b021b0b2a6a2533210819352b160b121b0a8b961b4527491b361b3ba93ba5375b150b140b1b781b03163b991b8a39596b492b498b395b385b394b381b3b04353b143b1))).map Grid.toRows)
private def box27970_6_gram64_run0 : Option (Grid 12) := box27970_6_gram64_run0Rows.map Grid.ofRows
private theorem box27970_6_gram64_run0_eq : (box27970_6_gram60_right.bind (run row27970Orientation.signs 32 0xa05450a3a053a0b2ba92a582ba62a862a06282b152b1b281928182712130321032b9a2b692b6b2a6a25352b1b2819281827152b021b03210b2a6a25352b152b021b03210b2a6a25352b021b0b2a6a2533210819352b160b121b0a8b961b4527491b361b3ba93ba5375b150b140b1b781b03163b991b8a39596b492b498b395b385b394b381b3b04353b143b1)) = box27970_6_gram64_run0 := by decide +kernel

private def box27970_6_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_6_gram64_run0.bind (run row27970Orientation.signs 32 0xa05450a3a053a0b2ba92a582ba62a862a06282b152b1b281928182712130321032b9a2b692b6b2a6a25352b1b2819281827152b021b03210b2a6a25352b152b021b03210b2a6a25352b021b0))).map Grid.toRows)
private def box27970_6_gram64_run32 : Option (Grid 12) := box27970_6_gram64_run32Rows.map Grid.ofRows
private theorem box27970_6_gram64_run32_eq : (box27970_6_gram64_run0.bind (run row27970Orientation.signs 32 0xa05450a3a053a0b2ba92a582ba62a862a06282b152b1b281928182712130321032b9a2b692b6b2a6a25352b1b2819281827152b021b03210b2a6a25352b152b021b03210b2a6a25352b021b0)) = box27970_6_gram64_run32 := by decide +kernel

private def box27970_6_gram64_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_6_gram64_run32.bind (run row27970Orientation.signs 6 0xa05450a3a053a0b2ba92a582))).map Grid.toRows)
private def box27970_6_gram64_run64 : Option (Grid 12) := box27970_6_gram64_run64Rows.map Grid.ofRows
private theorem box27970_6_gram64_run64_eq : (box27970_6_gram64_run32.bind (run row27970Orientation.signs 6 0xa05450a3a053a0b2ba92a582)) = box27970_6_gram64_run64 := by decide +kernel

private theorem box27970_6_gram64_run : box27970_6_gram60_right.bind (run row27970Orientation.signs 70 0xa05450a3a053a0b2ba92a582ba62a862a06282b152b1b281928182712130321032b9a2b692b6b2a6a25352b1b2819281827152b021b03210b2a6a25352b152b021b03210b2a6a25352b021b0b2a6a2533210819352b160b121b0a8b961b4527491b361b3ba93ba5375b150b140b1b781b03163b991b8a39596b492b498b395b385b394b381b3b04353b143b1) = box27970_6_gram64_run64 :=
  run_from_eq row27970Orientation.signs 32 38 0xa05450a3a053a0b2ba92a582ba62a862a06282b152b1b281928182712130321032b9a2b692b6b2a6a25352b1b2819281827152b021b03210b2a6a25352b152b021b03210b2a6a25352b021b0b2a6a2533210819352b160b121b0a8b961b4527491b361b3ba93ba5375b150b140b1b781b03163b991b8a39596b492b498b395b385b394b381b3b04353b143b1 box27970_6_gram64_run0_eq (run_from_eq row27970Orientation.signs 32 6 0xa05450a3a053a0b2ba92a582ba62a862a06282b152b1b281928182712130321032b9a2b692b6b2a6a25352b1b2819281827152b021b03210b2a6a25352b152b021b03210b2a6a25352b021b0 box27970_6_gram64_run32_eq (box27970_6_gram64_run64_eq))

def box27970_6_gram64 : Tree 12 := .close 70 0xa05450a3a053a0b2ba92a582ba62a862a06282b152b1b281928182712130321032b9a2b692b6b2a6a25352b1b2819281827152b021b03210b2a6a25352b152b021b03210b2a6a25352b021b0b2a6a2533210819352b160b121b0a8b961b4527491b361b3ba93ba5375b150b140b1b781b03163b991b8a39596b492b498b395b385b394b381b3b04353b143b1
private theorem box27970_6_gram64_checked : box27970_6_gram64.checkToFrom row27970Orientation.signs (fun _ => false) box27970_6_gram60_right = true :=
  Tree.checkToFrom_close_eq box27970_6_gram64_run (by decide +kernel)

def box27970_6_gram60 : Tree 12 := .split 8 0x75b471b4b274b78143b871b4b781b451 3 11 (-101574657136445) box27970_6_gram61 box27970_6_gram64
private theorem box27970_6_gram60_checked : box27970_6_gram60.checkToFrom row27970Orientation.signs (fun _ => false) box27970_6_gram59_left = true :=
  Tree.checkToFrom_split_eq box27970_6_gram60_run box27970_6_gram60_left_eq box27970_6_gram60_right_eq box27970_6_gram61_checked box27970_6_gram64_checked

private def box27970_6_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_6_gram59_right.bind (run row27970Orientation.signs 23 0x71b4b15443b1b781b451b154b45143b871b4b154b45185b4b154b451b154b781b45175b471b4b154b781b451b051))).map Grid.toRows)
private def box27970_6_gram65_run0 : Option (Grid 12) := box27970_6_gram65_run0Rows.map Grid.ofRows
private theorem box27970_6_gram65_run0_eq : (box27970_6_gram59_right.bind (run row27970Orientation.signs 23 0x71b4b15443b1b781b451b154b45143b871b4b154b45185b4b154b451b154b781b45175b471b4b154b781b451b051)) = box27970_6_gram65_run0 := by decide +kernel

private theorem box27970_6_gram65_run : box27970_6_gram59_right.bind (run row27970Orientation.signs 23 0x71b4b15443b1b781b451b154b45143b871b4b154b45185b4b154b451b154b781b45175b471b4b154b781b451b051) = box27970_6_gram65_run0 :=
  box27970_6_gram65_run0_eq

private def box27970_6_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_6_gram65_run0 0 0 3 11 (-101574657136445) false).map Grid.toRows)
private def box27970_6_gram65_left : Option (Grid 12) := box27970_6_gram65_leftRows.map Grid.ofRows
private theorem box27970_6_gram65_left_eq : splitChild? row27970Orientation.signs box27970_6_gram65_run0 0 0 3 11 (-101574657136445) false = box27970_6_gram65_left := by decide +kernel

private def box27970_6_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_6_gram65_run0 0 0 3 11 (-101574657136445) true).map Grid.toRows)
private def box27970_6_gram65_right : Option (Grid 12) := box27970_6_gram65_rightRows.map Grid.ofRows
private theorem box27970_6_gram65_right_eq : splitChild? row27970Orientation.signs box27970_6_gram65_run0 0 0 3 11 (-101574657136445) true = box27970_6_gram65_right := by decide +kernel

private def box27970_6_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_6_gram65_left.bind (run row27970Orientation.signs 32 0xb0a4b094a062a2b094a0ba9060a9b2a6a095ba74a253b05360b2a06250b1a791a281a87182715271b031403194b021903210a8b960b943b852b6b2a692a6a89571b4a18465b38593ba53a2539253b05384b143b150b1a7919281b451b7414031219063b992b7528792a6a895a39581b4a184b15495b385b3a8938593a1939683918390835273a253b0538271b4517541534163b997b873b843b8a39563b481b471b480b45274b15498b395b352b391b384b143b150b1b781b451b74175415341b0314031))).map Grid.toRows)
private def box27970_6_gram66_run0 : Option (Grid 12) := box27970_6_gram66_run0Rows.map Grid.ofRows
private theorem box27970_6_gram66_run0_eq : (box27970_6_gram65_left.bind (run row27970Orientation.signs 32 0xb0a4b094a062a2b094a0ba9060a9b2a6a095ba74a253b05360b2a06250b1a791a281a87182715271b031403194b021903210a8b960b943b852b6b2a692a6a89571b4a18465b38593ba53a2539253b05384b143b150b1a7919281b451b7414031219063b992b7528792a6a895a39581b4a184b15495b385b3a8938593a1939683918390835273a253b0538271b4517541534163b997b873b843b8a39563b481b471b480b45274b15498b395b352b391b384b143b150b1b781b451b74175415341b0314031)) = box27970_6_gram66_run0 := by decide +kernel

private def box27970_6_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_6_gram66_run0.bind (run row27970Orientation.signs 32 0xb0a4b094a062a2b094a0ba9060a9b2a6a095ba74a253b05360b2a06250b1a791a281a87182715271b031403194b021903210a8b960b943b852b6b2a692a6a89571b4a18465b38593ba53a2539253b05384b143b150b1a7919281b451b7414031219063b992b7528792a6a895a39581b4a184b15495b385b3a8938593a193968391839083))).map Grid.toRows)
private def box27970_6_gram66_run32 : Option (Grid 12) := box27970_6_gram66_run32Rows.map Grid.ofRows
private theorem box27970_6_gram66_run32_eq : (box27970_6_gram66_run0.bind (run row27970Orientation.signs 32 0xb0a4b094a062a2b094a0ba9060a9b2a6a095ba74a253b05360b2a06250b1a791a281a87182715271b031403194b021903210a8b960b943b852b6b2a692a6a89571b4a18465b38593ba53a2539253b05384b143b150b1a7919281b451b7414031219063b992b7528792a6a895a39581b4a184b15495b385b3a8938593a193968391839083)) = box27970_6_gram66_run32 := by decide +kernel

private def box27970_6_gram66_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_6_gram66_run32.bind (run row27970Orientation.signs 32 0xb0a4b094a062a2b094a0ba9060a9b2a6a095ba74a253b05360b2a06250b1a791a281a87182715271b031403194b021903210a8b960b943b852b6b2a692a6a89571b4a184))).map Grid.toRows)
private def box27970_6_gram66_run64 : Option (Grid 12) := box27970_6_gram66_run64Rows.map Grid.ofRows
private theorem box27970_6_gram66_run64_eq : (box27970_6_gram66_run32.bind (run row27970Orientation.signs 32 0xb0a4b094a062a2b094a0ba9060a9b2a6a095ba74a253b05360b2a06250b1a791a281a87182715271b031403194b021903210a8b960b943b852b6b2a692a6a89571b4a184)) = box27970_6_gram66_run64 := by decide +kernel

private def box27970_6_gram66_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_6_gram66_run64.bind (run row27970Orientation.signs 2 0xb0a4b094))).map Grid.toRows)
private def box27970_6_gram66_run96 : Option (Grid 12) := box27970_6_gram66_run96Rows.map Grid.ofRows
private theorem box27970_6_gram66_run96_eq : (box27970_6_gram66_run64.bind (run row27970Orientation.signs 2 0xb0a4b094)) = box27970_6_gram66_run96 := by decide +kernel

private theorem box27970_6_gram66_run : box27970_6_gram65_left.bind (run row27970Orientation.signs 98 0xb0a4b094a062a2b094a0ba9060a9b2a6a095ba74a253b05360b2a06250b1a791a281a87182715271b031403194b021903210a8b960b943b852b6b2a692a6a89571b4a18465b38593ba53a2539253b05384b143b150b1a7919281b451b7414031219063b992b7528792a6a895a39581b4a184b15495b385b3a8938593a1939683918390835273a253b0538271b4517541534163b997b873b843b8a39563b481b471b480b45274b15498b395b352b391b384b143b150b1b781b451b74175415341b0314031) = box27970_6_gram66_run96 :=
  run_from_eq row27970Orientation.signs 32 66 0xb0a4b094a062a2b094a0ba9060a9b2a6a095ba74a253b05360b2a06250b1a791a281a87182715271b031403194b021903210a8b960b943b852b6b2a692a6a89571b4a18465b38593ba53a2539253b05384b143b150b1a7919281b451b7414031219063b992b7528792a6a895a39581b4a184b15495b385b3a8938593a1939683918390835273a253b0538271b4517541534163b997b873b843b8a39563b481b471b480b45274b15498b395b352b391b384b143b150b1b781b451b74175415341b0314031 box27970_6_gram66_run0_eq (run_from_eq row27970Orientation.signs 32 34 0xb0a4b094a062a2b094a0ba9060a9b2a6a095ba74a253b05360b2a06250b1a791a281a87182715271b031403194b021903210a8b960b943b852b6b2a692a6a89571b4a18465b38593ba53a2539253b05384b143b150b1a7919281b451b7414031219063b992b7528792a6a895a39581b4a184b15495b385b3a8938593a193968391839083 box27970_6_gram66_run32_eq (run_from_eq row27970Orientation.signs 32 2 0xb0a4b094a062a2b094a0ba9060a9b2a6a095ba74a253b05360b2a06250b1a791a281a87182715271b031403194b021903210a8b960b943b852b6b2a692a6a89571b4a184 box27970_6_gram66_run64_eq (box27970_6_gram66_run96_eq)))

def box27970_6_gram66 : Tree 12 := .close 98 0xb0a4b094a062a2b094a0ba9060a9b2a6a095ba74a253b05360b2a06250b1a791a281a87182715271b031403194b021903210a8b960b943b852b6b2a692a6a89571b4a18465b38593ba53a2539253b05384b143b150b1a7919281b451b7414031219063b992b7528792a6a895a39581b4a184b15495b385b3a8938593a1939683918390835273a253b0538271b4517541534163b997b873b843b8a39563b481b471b480b45274b15498b395b352b391b384b143b150b1b781b451b74175415341b0314031
private theorem box27970_6_gram66_checked : box27970_6_gram66.checkToFrom row27970Orientation.signs (fun _ => false) box27970_6_gram65_left = true :=
  Tree.checkToFrom_close_eq box27970_6_gram66_run (by decide +kernel)

private def box27970_6_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_6_gram65_right.bind (run row27970Orientation.signs 32 0x5274b781754142b0a8b997b8b2a6a39571b495b3ba93ba53a253b05350b15341b0315287a39595b385b35273b05343b150b1b7818271b45175415341403173b843b871b4b15498b391b3b05343b150b1b781b451b7415341b031))).map Grid.toRows)
private def box27970_6_gram67_run0 : Option (Grid 12) := box27970_6_gram67_run0Rows.map Grid.ofRows
private theorem box27970_6_gram67_run0_eq : (box27970_6_gram65_right.bind (run row27970Orientation.signs 32 0x5274b781754142b0a8b997b8b2a6a39571b495b3ba93ba53a253b05350b15341b0315287a39595b385b35273b05343b150b1b7818271b45175415341403173b843b871b4b15498b391b3b05343b150b1b781b451b7415341b031)) = box27970_6_gram67_run0 := by decide +kernel

private def box27970_6_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_6_gram67_run0.bind (run row27970Orientation.signs 13 0x5274b781754142b0a8b997b8b2a6a39571b495b3ba93ba53a253))).map Grid.toRows)
private def box27970_6_gram67_run32 : Option (Grid 12) := box27970_6_gram67_run32Rows.map Grid.ofRows
private theorem box27970_6_gram67_run32_eq : (box27970_6_gram67_run0.bind (run row27970Orientation.signs 13 0x5274b781754142b0a8b997b8b2a6a39571b495b3ba93ba53a253)) = box27970_6_gram67_run32 := by decide +kernel

private theorem box27970_6_gram67_run : box27970_6_gram65_right.bind (run row27970Orientation.signs 45 0x5274b781754142b0a8b997b8b2a6a39571b495b3ba93ba53a253b05350b15341b0315287a39595b385b35273b05343b150b1b7818271b45175415341403173b843b871b4b15498b391b3b05343b150b1b781b451b7415341b031) = box27970_6_gram67_run32 :=
  run_from_eq row27970Orientation.signs 32 13 0x5274b781754142b0a8b997b8b2a6a39571b495b3ba93ba53a253b05350b15341b0315287a39595b385b35273b05343b150b1b7818271b45175415341403173b843b871b4b15498b391b3b05343b150b1b781b451b7415341b031 box27970_6_gram67_run0_eq (box27970_6_gram67_run32_eq)

private def box27970_6_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_6_gram67_run32 0 0 1 11 (98988658292984) false).map Grid.toRows)
private def box27970_6_gram67_left : Option (Grid 12) := box27970_6_gram67_leftRows.map Grid.ofRows
private theorem box27970_6_gram67_left_eq : splitChild? row27970Orientation.signs box27970_6_gram67_run32 0 0 1 11 (98988658292984) false = box27970_6_gram67_left := by decide +kernel

private def box27970_6_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_6_gram67_run32 0 0 1 11 (98988658292984) true).map Grid.toRows)
private def box27970_6_gram67_right : Option (Grid 12) := box27970_6_gram67_rightRows.map Grid.ofRows
private theorem box27970_6_gram67_right_eq : splitChild? row27970Orientation.signs box27970_6_gram67_run32 0 0 1 11 (98988658292984) true = box27970_6_gram67_right := by decide +kernel

private def box27970_6_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_6_gram67_left.bind (run row27970Orientation.signs 32 0x97212130321097b821b7b2a692a532a5a395ba74527495b3ba53a25352b1a791b7819281b741534152b042b021b0327097b873b891b892b7b2a692a6a39596b471b470b4a18495b394b381b3ba53a253a14384b153b143b152b170b140b1b451b741b031))).map Grid.toRows)
private def box27970_6_gram68_run0 : Option (Grid 12) := box27970_6_gram68_run0Rows.map Grid.ofRows
private theorem box27970_6_gram68_run0_eq : (box27970_6_gram67_left.bind (run row27970Orientation.signs 32 0x97212130321097b821b7b2a692a532a5a395ba74527495b3ba53a25352b1a791b7819281b741534152b042b021b0327097b873b891b892b7b2a692a6a39596b471b470b4a18495b394b381b3ba53a253a14384b153b143b152b170b140b1b451b741b031)) = box27970_6_gram68_run0 := by decide +kernel

private def box27970_6_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_6_gram68_run0.bind (run row27970Orientation.signs 18 0x97212130321097b821b7b2a692a532a5a395ba74527495b3ba53a25352b1a791b7819281))).map Grid.toRows)
private def box27970_6_gram68_run32 : Option (Grid 12) := box27970_6_gram68_run32Rows.map Grid.ofRows
private theorem box27970_6_gram68_run32_eq : (box27970_6_gram68_run0.bind (run row27970Orientation.signs 18 0x97212130321097b821b7b2a692a532a5a395ba74527495b3ba53a25352b1a791b7819281)) = box27970_6_gram68_run32 := by decide +kernel

private theorem box27970_6_gram68_run : box27970_6_gram67_left.bind (run row27970Orientation.signs 50 0x97212130321097b821b7b2a692a532a5a395ba74527495b3ba53a25352b1a791b7819281b741534152b042b021b0327097b873b891b892b7b2a692a6a39596b471b470b4a18495b394b381b3ba53a253a14384b153b143b152b170b140b1b451b741b031) = box27970_6_gram68_run32 :=
  run_from_eq row27970Orientation.signs 32 18 0x97212130321097b821b7b2a692a532a5a395ba74527495b3ba53a25352b1a791b7819281b741534152b042b021b0327097b873b891b892b7b2a692a6a39596b471b470b4a18495b394b381b3ba53a253a14384b153b143b152b170b140b1b451b741b031 box27970_6_gram68_run0_eq (box27970_6_gram68_run32_eq)

def box27970_6_gram68 : Tree 12 := .close 50 0x97212130321097b821b7b2a692a532a5a395ba74527495b3ba53a25352b1a791b7819281b741534152b042b021b0327097b873b891b892b7b2a692a6a39596b471b470b4a18495b394b381b3ba53a253a14384b153b143b152b170b140b1b451b741b031
private theorem box27970_6_gram68_checked : box27970_6_gram68.checkToFrom row27970Orientation.signs (fun _ => false) box27970_6_gram67_left = true :=
  Tree.checkToFrom_close_eq box27970_6_gram68_run (by decide +kernel)

private def box27970_6_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_6_gram67_right.bind (run row27970Orientation.signs 1 0x41b5))).map Grid.toRows)
private def box27970_6_gram69_run0 : Option (Grid 12) := box27970_6_gram69_run0Rows.map Grid.ofRows
private theorem box27970_6_gram69_run0_eq : (box27970_6_gram67_right.bind (run row27970Orientation.signs 1 0x41b5)) = box27970_6_gram69_run0 := by decide +kernel

private theorem box27970_6_gram69_run : box27970_6_gram67_right.bind (run row27970Orientation.signs 1 0x41b5) = box27970_6_gram69_run0 :=
  box27970_6_gram69_run0_eq

def box27970_6_gram69 : Tree 12 := .close 1 0x41b5
private theorem box27970_6_gram69_checked : box27970_6_gram69.checkToFrom row27970Orientation.signs (fun _ => false) box27970_6_gram67_right = true :=
  Tree.checkToFrom_close_eq box27970_6_gram69_run (by decide +kernel)

def box27970_6_gram67 : Tree 12 := .split 45 0x5274b781754142b0a8b997b8b2a6a39571b495b3ba93ba53a253b05350b15341b0315287a39595b385b35273b05343b150b1b7818271b45175415341403173b843b871b4b15498b391b3b05343b150b1b781b451b7415341b031 1 11 (98988658292984) box27970_6_gram68 box27970_6_gram69
private theorem box27970_6_gram67_checked : box27970_6_gram67.checkToFrom row27970Orientation.signs (fun _ => false) box27970_6_gram65_right = true :=
  Tree.checkToFrom_split_eq box27970_6_gram67_run box27970_6_gram67_left_eq box27970_6_gram67_right_eq box27970_6_gram68_checked box27970_6_gram69_checked

def box27970_6_gram65 : Tree 12 := .split 23 0x71b4b15443b1b781b451b154b45143b871b4b154b45185b4b154b451b154b781b45175b471b4b154b781b451b051 3 11 (-101574657136445) box27970_6_gram66 box27970_6_gram67
private theorem box27970_6_gram65_checked : box27970_6_gram65.checkToFrom row27970Orientation.signs (fun _ => false) box27970_6_gram59_right = true :=
  Tree.checkToFrom_split_eq box27970_6_gram65_run box27970_6_gram65_left_eq box27970_6_gram65_right_eq box27970_6_gram66_checked box27970_6_gram67_checked

def box27970_6_gram59 : Tree 12 := .split 0 0x0 1 11 (89815473589112) box27970_6_gram60 box27970_6_gram65
private theorem box27970_6_gram59_checked : box27970_6_gram59.checkToFrom row27970Orientation.signs (fun _ => false) box27970_6_gram58_left = true :=
  Tree.checkToFrom_split_eq box27970_6_gram59_run box27970_6_gram59_left_eq box27970_6_gram59_right_eq box27970_6_gram60_checked box27970_6_gram65_checked

private def box27970_6_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_6_gram58_right.bind (run row27970Orientation.signs 1 0x98b3))).map Grid.toRows)
private def box27970_6_gram70_run0 : Option (Grid 12) := box27970_6_gram70_run0Rows.map Grid.ofRows
private theorem box27970_6_gram70_run0_eq : (box27970_6_gram58_right.bind (run row27970Orientation.signs 1 0x98b3)) = box27970_6_gram70_run0 := by decide +kernel

private theorem box27970_6_gram70_run : box27970_6_gram58_right.bind (run row27970Orientation.signs 1 0x98b3) = box27970_6_gram70_run0 :=
  box27970_6_gram70_run0_eq

private def box27970_6_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_6_gram70_run0 0 0 1 11 (89815473589112) false).map Grid.toRows)
private def box27970_6_gram70_left : Option (Grid 12) := box27970_6_gram70_leftRows.map Grid.ofRows
private theorem box27970_6_gram70_left_eq : splitChild? row27970Orientation.signs box27970_6_gram70_run0 0 0 1 11 (89815473589112) false = box27970_6_gram70_left := by decide +kernel

private def box27970_6_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_6_gram70_run0 0 0 1 11 (89815473589112) true).map Grid.toRows)
private def box27970_6_gram70_right : Option (Grid 12) := box27970_6_gram70_rightRows.map Grid.ofRows
private theorem box27970_6_gram70_right_eq : splitChild? row27970Orientation.signs box27970_6_gram70_run0 0 0 1 11 (89815473589112) true = box27970_6_gram70_right := by decide +kernel

private def box27970_6_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_6_gram70_left.bind (run row27970Orientation.signs 32 0x52a992b8a2b6b2a6a29552749283ba6282b152b142b1b28182712130321032b1213092b6b2a682a6a25352b132b1b2a6527452b3a25342b132b152b021b03210b2a6a25352b021b03210b2a6a253527121b03210b2a6a253527121b03210a8b9ba4375b150b1b781b03121b05210a39575b471b4b27481b3b043504353b143b1b781b451b031))).map Grid.toRows)
private def box27970_6_gram71_run0 : Option (Grid 12) := box27970_6_gram71_run0Rows.map Grid.ofRows
private theorem box27970_6_gram71_run0_eq : (box27970_6_gram70_left.bind (run row27970Orientation.signs 32 0x52a992b8a2b6b2a6a29552749283ba6282b152b142b1b28182712130321032b1213092b6b2a682a6a25352b132b1b2a6527452b3a25342b132b152b021b03210b2a6a25352b021b03210b2a6a253527121b03210b2a6a253527121b03210a8b9ba4375b150b1b781b03121b05210a39575b471b4b27481b3b043504353b143b1b781b451b031)) = box27970_6_gram71_run0 := by decide +kernel

private def box27970_6_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_6_gram71_run0.bind (run row27970Orientation.signs 32 0x52a992b8a2b6b2a6a29552749283ba6282b152b142b1b28182712130321032b1213092b6b2a682a6a25352b132b1b2a6527452b3a25342b132b152b021b03210b2a6a25352b0))).map Grid.toRows)
private def box27970_6_gram71_run32 : Option (Grid 12) := box27970_6_gram71_run32Rows.map Grid.ofRows
private theorem box27970_6_gram71_run32_eq : (box27970_6_gram71_run0.bind (run row27970Orientation.signs 32 0x52a992b8a2b6b2a6a29552749283ba6282b152b142b1b28182712130321032b1213092b6b2a682a6a25352b132b1b2a6527452b3a25342b132b152b021b03210b2a6a25352b0)) = box27970_6_gram71_run32 := by decide +kernel

private def box27970_6_gram71_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_6_gram71_run32.bind (run row27970Orientation.signs 3 0x52a992b8a2b6))).map Grid.toRows)
private def box27970_6_gram71_run64 : Option (Grid 12) := box27970_6_gram71_run64Rows.map Grid.ofRows
private theorem box27970_6_gram71_run64_eq : (box27970_6_gram71_run32.bind (run row27970Orientation.signs 3 0x52a992b8a2b6)) = box27970_6_gram71_run64 := by decide +kernel

private theorem box27970_6_gram71_run : box27970_6_gram70_left.bind (run row27970Orientation.signs 67 0x52a992b8a2b6b2a6a29552749283ba6282b152b142b1b28182712130321032b1213092b6b2a682a6a25352b132b1b2a6527452b3a25342b132b152b021b03210b2a6a25352b021b03210b2a6a253527121b03210b2a6a253527121b03210a8b9ba4375b150b1b781b03121b05210a39575b471b4b27481b3b043504353b143b1b781b451b031) = box27970_6_gram71_run64 :=
  run_from_eq row27970Orientation.signs 32 35 0x52a992b8a2b6b2a6a29552749283ba6282b152b142b1b28182712130321032b1213092b6b2a682a6a25352b132b1b2a6527452b3a25342b132b152b021b03210b2a6a25352b021b03210b2a6a253527121b03210b2a6a253527121b03210a8b9ba4375b150b1b781b03121b05210a39575b471b4b27481b3b043504353b143b1b781b451b031 box27970_6_gram71_run0_eq (run_from_eq row27970Orientation.signs 32 3 0x52a992b8a2b6b2a6a29552749283ba6282b152b142b1b28182712130321032b1213092b6b2a682a6a25352b132b1b2a6527452b3a25342b132b152b021b03210b2a6a25352b0 box27970_6_gram71_run32_eq (box27970_6_gram71_run64_eq))

def box27970_6_gram71 : Tree 12 := .close 67 0x52a992b8a2b6b2a6a29552749283ba6282b152b142b1b28182712130321032b1213092b6b2a682a6a25352b132b1b2a6527452b3a25342b132b152b021b03210b2a6a25352b021b03210b2a6a253527121b03210b2a6a253527121b03210a8b9ba4375b150b1b781b03121b05210a39575b471b4b27481b3b043504353b143b1b781b451b031
private theorem box27970_6_gram71_checked : box27970_6_gram71.checkToFrom row27970Orientation.signs (fun _ => false) box27970_6_gram70_left = true :=
  Tree.checkToFrom_close_eq box27970_6_gram71_run (by decide +kernel)

private def box27970_6_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_6_gram70_right.bind (run row27970Orientation.signs 32 0xa8b95287a3955274b15485b3ba53b4517541534142b021b0a39585b471b4b274b15484b143b140b1b7818271b45171b4b154b781b4515341b03171b4b15443b1b781b45171b4b154b781b451b154b451b154b04343b1b451b154b45143b875b471b4b154b781b451))).map Grid.toRows)
private def box27970_6_gram72_run0 : Option (Grid 12) := box27970_6_gram72_run0Rows.map Grid.ofRows
private theorem box27970_6_gram72_run0_eq : (box27970_6_gram70_right.bind (run row27970Orientation.signs 32 0xa8b95287a3955274b15485b3ba53b4517541534142b021b0a39585b471b4b274b15484b143b140b1b7818271b45171b4b154b781b4515341b03171b4b15443b1b781b45171b4b154b781b451b154b451b154b04343b1b451b154b45143b875b471b4b154b781b451)) = box27970_6_gram72_run0 := by decide +kernel

private def box27970_6_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_6_gram72_run0.bind (run row27970Orientation.signs 20 0xa8b95287a3955274b15485b3ba53b4517541534142b021b0a39585b471b4b274b15484b143b140b1))).map Grid.toRows)
private def box27970_6_gram72_run32 : Option (Grid 12) := box27970_6_gram72_run32Rows.map Grid.ofRows
private theorem box27970_6_gram72_run32_eq : (box27970_6_gram72_run0.bind (run row27970Orientation.signs 20 0xa8b95287a3955274b15485b3ba53b4517541534142b021b0a39585b471b4b274b15484b143b140b1)) = box27970_6_gram72_run32 := by decide +kernel

private theorem box27970_6_gram72_run : box27970_6_gram70_right.bind (run row27970Orientation.signs 52 0xa8b95287a3955274b15485b3ba53b4517541534142b021b0a39585b471b4b274b15484b143b140b1b7818271b45171b4b154b781b4515341b03171b4b15443b1b781b45171b4b154b781b451b154b451b154b04343b1b451b154b45143b875b471b4b154b781b451) = box27970_6_gram72_run32 :=
  run_from_eq row27970Orientation.signs 32 20 0xa8b95287a3955274b15485b3ba53b4517541534142b021b0a39585b471b4b274b15484b143b140b1b7818271b45171b4b154b781b4515341b03171b4b15443b1b781b45171b4b154b781b451b154b451b154b04343b1b451b154b45143b875b471b4b154b781b451 box27970_6_gram72_run0_eq (box27970_6_gram72_run32_eq)

private def box27970_6_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_6_gram72_run32 0 0 3 11 (-78285928836312) false).map Grid.toRows)
private def box27970_6_gram72_left : Option (Grid 12) := box27970_6_gram72_leftRows.map Grid.ofRows
private theorem box27970_6_gram72_left_eq : splitChild? row27970Orientation.signs box27970_6_gram72_run32 0 0 3 11 (-78285928836312) false = box27970_6_gram72_left := by decide +kernel

private def box27970_6_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_6_gram72_run32 0 0 3 11 (-78285928836312) true).map Grid.toRows)
private def box27970_6_gram72_right : Option (Grid 12) := box27970_6_gram72_rightRows.map Grid.ofRows
private theorem box27970_6_gram72_right_eq : splitChild? row27970Orientation.signs box27970_6_gram72_run32 0 0 3 11 (-78285928836312) true = box27970_6_gram72_right := by decide +kernel

private def box27970_6_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_6_gram72_left.bind (run row27970Orientation.signs 32 0x52a992b8a2b6b2a682a6ba62a85252b1a281b2718271b7412130321032b9b2a692a5a1845274a25352b1927142b021b0321092b6b2a65274b154ba53a25352b140b192818271b45152b042b021b03210a8b9b2a6a39592b495b381b3ba53a25350b1534121b097b894b85287b2a6a39598b395b385b391b3ba53a253a14353b143b1b0313210))).map Grid.toRows)
private def box27970_6_gram73_run0 : Option (Grid 12) := box27970_6_gram73_run0Rows.map Grid.ofRows
private theorem box27970_6_gram73_run0_eq : (box27970_6_gram72_left.bind (run row27970Orientation.signs 32 0x52a992b8a2b6b2a682a6ba62a85252b1a281b2718271b7412130321032b9b2a692a5a1845274a25352b1927142b021b0321092b6b2a65274b154ba53a25352b140b192818271b45152b042b021b03210a8b9b2a6a39592b495b381b3ba53a25350b1534121b097b894b85287b2a6a39598b395b385b391b3ba53a253a14353b143b1b0313210)) = box27970_6_gram73_run0 := by decide +kernel

private def box27970_6_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_6_gram73_run0.bind (run row27970Orientation.signs 32 0x52a992b8a2b6b2a682a6ba62a85252b1a281b2718271b7412130321032b9b2a692a5a1845274a25352b1927142b021b0321092b6b2a65274b154ba53a25352b140b192818271))).map Grid.toRows)
private def box27970_6_gram73_run32 : Option (Grid 12) := box27970_6_gram73_run32Rows.map Grid.ofRows
private theorem box27970_6_gram73_run32_eq : (box27970_6_gram73_run0.bind (run row27970Orientation.signs 32 0x52a992b8a2b6b2a682a6ba62a85252b1a281b2718271b7412130321032b9b2a692a5a1845274a25352b1927142b021b0321092b6b2a65274b154ba53a25352b140b192818271)) = box27970_6_gram73_run32 := by decide +kernel

private def box27970_6_gram73_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_6_gram73_run32.bind (run row27970Orientation.signs 3 0x52a992b8a2b6))).map Grid.toRows)
private def box27970_6_gram73_run64 : Option (Grid 12) := box27970_6_gram73_run64Rows.map Grid.ofRows
private theorem box27970_6_gram73_run64_eq : (box27970_6_gram73_run32.bind (run row27970Orientation.signs 3 0x52a992b8a2b6)) = box27970_6_gram73_run64 := by decide +kernel

private theorem box27970_6_gram73_run : box27970_6_gram72_left.bind (run row27970Orientation.signs 67 0x52a992b8a2b6b2a682a6ba62a85252b1a281b2718271b7412130321032b9b2a692a5a1845274a25352b1927142b021b0321092b6b2a65274b154ba53a25352b140b192818271b45152b042b021b03210a8b9b2a6a39592b495b381b3ba53a25350b1534121b097b894b85287b2a6a39598b395b385b391b3ba53a253a14353b143b1b0313210) = box27970_6_gram73_run64 :=
  run_from_eq row27970Orientation.signs 32 35 0x52a992b8a2b6b2a682a6ba62a85252b1a281b2718271b7412130321032b9b2a692a5a1845274a25352b1927142b021b0321092b6b2a65274b154ba53a25352b140b192818271b45152b042b021b03210a8b9b2a6a39592b495b381b3ba53a25350b1534121b097b894b85287b2a6a39598b395b385b391b3ba53a253a14353b143b1b0313210 box27970_6_gram73_run0_eq (run_from_eq row27970Orientation.signs 32 3 0x52a992b8a2b6b2a682a6ba62a85252b1a281b2718271b7412130321032b9b2a692a5a1845274a25352b1927142b021b0321092b6b2a65274b154ba53a25352b140b192818271 box27970_6_gram73_run32_eq (box27970_6_gram73_run64_eq))

def box27970_6_gram73 : Tree 12 := .close 67 0x52a992b8a2b6b2a682a6ba62a85252b1a281b2718271b7412130321032b9b2a692a5a1845274a25352b1927142b021b0321092b6b2a65274b154ba53a25352b140b192818271b45152b042b021b03210a8b9b2a6a39592b495b381b3ba53a25350b1534121b097b894b85287b2a6a39598b395b385b391b3ba53a253a14353b143b1b0313210
private theorem box27970_6_gram73_checked : box27970_6_gram73.checkToFrom row27970Orientation.signs (fun _ => false) box27970_6_gram72_left = true :=
  Tree.checkToFrom_close_eq box27970_6_gram73_run (by decide +kernel)

private def box27970_6_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_6_gram72_right.bind (run row27970Orientation.signs 32 0xb0a4a053ba43ba62a062a35252b160b150b140b1b281a281827161b021b0b2103210a8b961a852872187b2a682a6a395a184ba53a28182715341b03121b0a8b961b8b2a6a395a184b15498b395b385b381b3ba53a253a14384b153b143b1b451b0313210))).map Grid.toRows)
private def box27970_6_gram74_run0 : Option (Grid 12) := box27970_6_gram74_run0Rows.map Grid.ofRows
private theorem box27970_6_gram74_run0_eq : (box27970_6_gram72_right.bind (run row27970Orientation.signs 32 0xb0a4a053ba43ba62a062a35252b160b150b140b1b281a281827161b021b0b2103210a8b961a852872187b2a682a6a395a184ba53a28182715341b03121b0a8b961b8b2a6a395a184b15498b395b385b381b3ba53a253a14384b153b143b1b451b0313210)) = box27970_6_gram74_run0 := by decide +kernel

private def box27970_6_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_6_gram74_run0.bind (run row27970Orientation.signs 18 0xb0a4a053ba43ba62a062a35252b160b150b140b1b281a281827161b021b0b2103210a8b9))).map Grid.toRows)
private def box27970_6_gram74_run32 : Option (Grid 12) := box27970_6_gram74_run32Rows.map Grid.ofRows
private theorem box27970_6_gram74_run32_eq : (box27970_6_gram74_run0.bind (run row27970Orientation.signs 18 0xb0a4a053ba43ba62a062a35252b160b150b140b1b281a281827161b021b0b2103210a8b9)) = box27970_6_gram74_run32 := by decide +kernel

private theorem box27970_6_gram74_run : box27970_6_gram72_right.bind (run row27970Orientation.signs 50 0xb0a4a053ba43ba62a062a35252b160b150b140b1b281a281827161b021b0b2103210a8b961a852872187b2a682a6a395a184ba53a28182715341b03121b0a8b961b8b2a6a395a184b15498b395b385b381b3ba53a253a14384b153b143b1b451b0313210) = box27970_6_gram74_run32 :=
  run_from_eq row27970Orientation.signs 32 18 0xb0a4a053ba43ba62a062a35252b160b150b140b1b281a281827161b021b0b2103210a8b961a852872187b2a682a6a395a184ba53a28182715341b03121b0a8b961b8b2a6a395a184b15498b395b385b381b3ba53a253a14384b153b143b1b451b0313210 box27970_6_gram74_run0_eq (box27970_6_gram74_run32_eq)

def box27970_6_gram74 : Tree 12 := .close 50 0xb0a4a053ba43ba62a062a35252b160b150b140b1b281a281827161b021b0b2103210a8b961a852872187b2a682a6a395a184ba53a28182715341b03121b0a8b961b8b2a6a395a184b15498b395b385b381b3ba53a253a14384b153b143b1b451b0313210
private theorem box27970_6_gram74_checked : box27970_6_gram74.checkToFrom row27970Orientation.signs (fun _ => false) box27970_6_gram72_right = true :=
  Tree.checkToFrom_close_eq box27970_6_gram74_run (by decide +kernel)

def box27970_6_gram72 : Tree 12 := .split 52 0xa8b95287a3955274b15485b3ba53b4517541534142b021b0a39585b471b4b274b15484b143b140b1b7818271b45171b4b154b781b4515341b03171b4b15443b1b781b45171b4b154b781b451b154b451b154b04343b1b451b154b45143b875b471b4b154b781b451 3 11 (-78285928836312) box27970_6_gram73 box27970_6_gram74
private theorem box27970_6_gram72_checked : box27970_6_gram72.checkToFrom row27970Orientation.signs (fun _ => false) box27970_6_gram70_right = true :=
  Tree.checkToFrom_split_eq box27970_6_gram72_run box27970_6_gram72_left_eq box27970_6_gram72_right_eq box27970_6_gram73_checked box27970_6_gram74_checked

def box27970_6_gram70 : Tree 12 := .split 1 0x98b3 1 11 (89815473589112) box27970_6_gram71 box27970_6_gram72
private theorem box27970_6_gram70_checked : box27970_6_gram70.checkToFrom row27970Orientation.signs (fun _ => false) box27970_6_gram58_right = true :=
  Tree.checkToFrom_split_eq box27970_6_gram70_run box27970_6_gram70_left_eq box27970_6_gram70_right_eq box27970_6_gram71_checked box27970_6_gram72_checked

def box27970_6_gram58 : Tree 12 := .split 0 0x0 3 11 (-89930292986378) box27970_6_gram59 box27970_6_gram70
theorem box27970_6_gram58_checked : box27970_6_gram58.checkToFrom row27970Orientation.signs (fun _ => false) box27970_6_gram46_right = true :=
  Tree.checkToFrom_split_eq box27970_6_gram58_run box27970_6_gram58_left_eq box27970_6_gram58_right_eq box27970_6_gram59_checked box27970_6_gram70_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
