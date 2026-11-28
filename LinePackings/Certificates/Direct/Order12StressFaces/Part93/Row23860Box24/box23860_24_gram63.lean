module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box24.Bounds

/-! # Gram checks for row 23860 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23860_24_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_24_gram62_left.bind (run row23860Orientation.signs 4 0x43108451405154b1))).map Grid.toRows)
private def box23860_24_gram63_run0 : Option (Grid 12) := box23860_24_gram63_run0Rows.map Grid.ofRows
private theorem box23860_24_gram63_run0_eq : (box23860_24_gram62_left.bind (run row23860Orientation.signs 4 0x43108451405154b1)) = box23860_24_gram63_run0 := by decide +kernel

private theorem box23860_24_gram63_run : box23860_24_gram62_left.bind (run row23860Orientation.signs 4 0x43108451405154b1) = box23860_24_gram63_run0 :=
  box23860_24_gram63_run0_eq

private def box23860_24_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_24_gram63_run0 0 0 0 5 (177714832757619) false).map Grid.toRows)
private def box23860_24_gram63_left : Option (Grid 12) := box23860_24_gram63_leftRows.map Grid.ofRows
private theorem box23860_24_gram63_left_eq : splitChild? row23860Orientation.signs box23860_24_gram63_run0 0 0 0 5 (177714832757619) false = box23860_24_gram63_left := by decide +kernel

private def box23860_24_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_24_gram63_run0 0 0 0 5 (177714832757619) true).map Grid.toRows)
private def box23860_24_gram63_right : Option (Grid 12) := box23860_24_gram63_rightRows.map Grid.ofRows
private theorem box23860_24_gram63_right_eq : splitChild? row23860Orientation.signs box23860_24_gram63_run0 0 0 0 5 (177714832757619) true = box23860_24_gram63_right := by decide +kernel

private def box23860_24_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_24_gram63_left.bind (run row23860Orientation.signs 32 0x7385a37263527532713221307120321095b673857053a243a3727532425164b0b9609460213032107385a243a3726052753242516540213032107385a5b4ba6464b0605270324351b051405121505310))).map Grid.toRows)
private def box23860_24_gram64_run0 : Option (Grid 12) := box23860_24_gram64_run0Rows.map Grid.ofRows
private theorem box23860_24_gram64_run0_eq : (box23860_24_gram63_left.bind (run row23860Orientation.signs 32 0x7385a37263527532713221307120321095b673857053a243a3727532425164b0b9609460213032107385a243a3726052753242516540213032107385a5b4ba6464b0605270324351b051405121505310)) = box23860_24_gram64_run0 := by decide +kernel

private def box23860_24_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_24_gram64_run0.bind (run row23860Orientation.signs 8 0x7385a372635275327132213071203210))).map Grid.toRows)
private def box23860_24_gram64_run32 : Option (Grid 12) := box23860_24_gram64_run32Rows.map Grid.ofRows
private theorem box23860_24_gram64_run32_eq : (box23860_24_gram64_run0.bind (run row23860Orientation.signs 8 0x7385a372635275327132213071203210)) = box23860_24_gram64_run32 := by decide +kernel

private theorem box23860_24_gram64_run : box23860_24_gram63_left.bind (run row23860Orientation.signs 40 0x7385a37263527532713221307120321095b673857053a243a3727532425164b0b9609460213032107385a243a3726052753242516540213032107385a5b4ba6464b0605270324351b051405121505310) = box23860_24_gram64_run32 :=
  run_from_eq row23860Orientation.signs 32 8 0x7385a37263527532713221307120321095b673857053a243a3727532425164b0b9609460213032107385a243a3726052753242516540213032107385a5b4ba6464b0605270324351b051405121505310 box23860_24_gram64_run0_eq (box23860_24_gram64_run32_eq)

private def box23860_24_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_24_gram64_run32 0 0 1 11 (98205705078224) false).map Grid.toRows)
private def box23860_24_gram64_left : Option (Grid 12) := box23860_24_gram64_leftRows.map Grid.ofRows
private theorem box23860_24_gram64_left_eq : splitChild? row23860Orientation.signs box23860_24_gram64_run32 0 0 1 11 (98205705078224) false = box23860_24_gram64_left := by decide +kernel

private def box23860_24_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_24_gram64_run32 0 0 1 11 (98205705078224) true).map Grid.toRows)
private def box23860_24_gram64_right : Option (Grid 12) := box23860_24_gram64_rightRows.map Grid.ofRows
private theorem box23860_24_gram64_right_eq : splitChild? row23860Orientation.signs box23860_24_gram64_run32 0 0 1 11 (98205705078224) true = box23860_24_gram64_right := by decide +kernel

private def box23860_24_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_24_gram64_left.bind (run row23860Orientation.signs 32 0xa598a597957698a597a5a8959785a87576a495a3a6939863a5439543863276327532653264b0a640a3b974a963a994a7957697a573a5a3957385a37597538253a543a043a072753286b1ba40a640a3b974a997a5a3957385a3759753a543a243a043a072753285b1ba40813095b6a3957385a37580b4a09495b3a543a243a072753285b184b17621b960946084308130742095b6a395738580b44253a543a2436042753285b184b164b061b0b96084308130431095b6a395738580b44253a543a3726042753243514251405164b0b96095408430b310738580b485b184b154b1b051))).map Grid.toRows)
private def box23860_24_gram65_run0 : Option (Grid 12) := box23860_24_gram65_run0Rows.map Grid.ofRows
private theorem box23860_24_gram65_run0_eq : (box23860_24_gram64_left.bind (run row23860Orientation.signs 32 0xa598a597957698a597a5a8959785a87576a495a3a6939863a5439543863276327532653264b0a640a3b974a963a994a7957697a573a5a3957385a37597538253a543a043a072753286b1ba40a640a3b974a997a5a3957385a3759753a543a243a043a072753285b1ba40813095b6a3957385a37580b4a09495b3a543a243a072753285b184b17621b960946084308130742095b6a395738580b44253a543a2436042753285b184b164b061b0b96084308130431095b6a395738580b44253a543a3726042753243514251405164b0b96095408430b310738580b485b184b154b1b051)) = box23860_24_gram65_run0 := by decide +kernel

private def box23860_24_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_24_gram65_run0.bind (run row23860Orientation.signs 32 0xa598a597957698a597a5a8959785a87576a495a3a6939863a5439543863276327532653264b0a640a3b974a963a994a7957697a573a5a3957385a37597538253a543a043a072753286b1ba40a640a3b974a997a5a3957385a3759753a543a243a043a072753285b1ba40813095b6a3957385a37580b4a09495b3a543a243a072753285b184b17621b960946084308130742095b6a395738580b44253a543a2436042))).map Grid.toRows)
private def box23860_24_gram65_run32 : Option (Grid 12) := box23860_24_gram65_run32Rows.map Grid.ofRows
private theorem box23860_24_gram65_run32_eq : (box23860_24_gram65_run0.bind (run row23860Orientation.signs 32 0xa598a597957698a597a5a8959785a87576a495a3a6939863a5439543863276327532653264b0a640a3b974a963a994a7957697a573a5a3957385a37597538253a543a043a072753286b1ba40a640a3b974a997a5a3957385a3759753a543a243a043a072753285b1ba40813095b6a3957385a37580b4a09495b3a543a243a072753285b184b17621b960946084308130742095b6a395738580b44253a543a2436042)) = box23860_24_gram65_run32 := by decide +kernel

private def box23860_24_gram65_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_24_gram65_run32.bind (run row23860Orientation.signs 32 0xa598a597957698a597a5a8959785a87576a495a3a6939863a5439543863276327532653264b0a640a3b974a963a994a7957697a573a5a3957385a37597538253a543a043a072753286b1ba40a640a3b974a997a5a3957385a3759753a543a243a043))).map Grid.toRows)
private def box23860_24_gram65_run64 : Option (Grid 12) := box23860_24_gram65_run64Rows.map Grid.ofRows
private theorem box23860_24_gram65_run64_eq : (box23860_24_gram65_run32.bind (run row23860Orientation.signs 32 0xa598a597957698a597a5a8959785a87576a495a3a6939863a5439543863276327532653264b0a640a3b974a963a994a7957697a573a5a3957385a37597538253a543a043a072753286b1ba40a640a3b974a997a5a3957385a3759753a543a243a043)) = box23860_24_gram65_run64 := by decide +kernel

private def box23860_24_gram65_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_24_gram65_run64.bind (run row23860Orientation.signs 17 0xa598a597957698a597a5a8959785a87576a495a3a6939863a5439543863276327532))).map Grid.toRows)
private def box23860_24_gram65_run96 : Option (Grid 12) := box23860_24_gram65_run96Rows.map Grid.ofRows
private theorem box23860_24_gram65_run96_eq : (box23860_24_gram65_run64.bind (run row23860Orientation.signs 17 0xa598a597957698a597a5a8959785a87576a495a3a6939863a5439543863276327532)) = box23860_24_gram65_run96 := by decide +kernel

private theorem box23860_24_gram65_run : box23860_24_gram64_left.bind (run row23860Orientation.signs 113 0xa598a597957698a597a5a8959785a87576a495a3a6939863a5439543863276327532653264b0a640a3b974a963a994a7957697a573a5a3957385a37597538253a543a043a072753286b1ba40a640a3b974a997a5a3957385a3759753a543a243a043a072753285b1ba40813095b6a3957385a37580b4a09495b3a543a243a072753285b184b17621b960946084308130742095b6a395738580b44253a543a2436042753285b184b164b061b0b96084308130431095b6a395738580b44253a543a3726042753243514251405164b0b96095408430b310738580b485b184b154b1b051) = box23860_24_gram65_run96 :=
  run_from_eq row23860Orientation.signs 32 81 0xa598a597957698a597a5a8959785a87576a495a3a6939863a5439543863276327532653264b0a640a3b974a963a994a7957697a573a5a3957385a37597538253a543a043a072753286b1ba40a640a3b974a997a5a3957385a3759753a543a243a043a072753285b1ba40813095b6a3957385a37580b4a09495b3a543a243a072753285b184b17621b960946084308130742095b6a395738580b44253a543a2436042753285b184b164b061b0b96084308130431095b6a395738580b44253a543a3726042753243514251405164b0b96095408430b310738580b485b184b154b1b051 box23860_24_gram65_run0_eq (run_from_eq row23860Orientation.signs 32 49 0xa598a597957698a597a5a8959785a87576a495a3a6939863a5439543863276327532653264b0a640a3b974a963a994a7957697a573a5a3957385a37597538253a543a043a072753286b1ba40a640a3b974a997a5a3957385a3759753a543a243a043a072753285b1ba40813095b6a3957385a37580b4a09495b3a543a243a072753285b184b17621b960946084308130742095b6a395738580b44253a543a2436042 box23860_24_gram65_run32_eq (run_from_eq row23860Orientation.signs 32 17 0xa598a597957698a597a5a8959785a87576a495a3a6939863a5439543863276327532653264b0a640a3b974a963a994a7957697a573a5a3957385a37597538253a543a043a072753286b1ba40a640a3b974a997a5a3957385a3759753a543a243a043 box23860_24_gram65_run64_eq (box23860_24_gram65_run96_eq)))

def box23860_24_gram65 : Tree 12 := .close 113 0xa598a597957698a597a5a8959785a87576a495a3a6939863a5439543863276327532653264b0a640a3b974a963a994a7957697a573a5a3957385a37597538253a543a043a072753286b1ba40a640a3b974a997a5a3957385a3759753a543a243a043a072753285b1ba40813095b6a3957385a37580b4a09495b3a543a243a072753285b184b17621b960946084308130742095b6a395738580b44253a543a2436042753285b184b164b061b0b96084308130431095b6a395738580b44253a543a3726042753243514251405164b0b96095408430b310738580b485b184b154b1b051
private theorem box23860_24_gram65_checked : box23860_24_gram65.checkToFrom row23860Orientation.signs (fun _ => false) box23860_24_gram64_left = true :=
  Tree.checkToFrom_close_eq box23860_24_gram65_run (by decide +kernel)

private def box23860_24_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_24_gram64_right.bind (run row23860Orientation.signs 32 0x6031613063a9a375a5436042753264b0a64073a5a3957385a375a543a043a0726042753285b164b0813095b6a3957385a37580b44253a543a243753285b184b1b96084308130431095b6a395738580b44253a5436042753243514251405164b0b960843061b5a395738580b495b34253a54395436042753285b184b154b142b1b351b251b051))).map Grid.toRows)
private def box23860_24_gram66_run0 : Option (Grid 12) := box23860_24_gram66_run0Rows.map Grid.ofRows
private theorem box23860_24_gram66_run0_eq : (box23860_24_gram64_right.bind (run row23860Orientation.signs 32 0x6031613063a9a375a5436042753264b0a64073a5a3957385a375a543a043a0726042753285b164b0813095b6a3957385a37580b44253a543a243753285b184b1b96084308130431095b6a395738580b44253a5436042753243514251405164b0b960843061b5a395738580b495b34253a54395436042753285b184b154b142b1b351b251b051)) = box23860_24_gram66_run0 := by decide +kernel

private def box23860_24_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_24_gram66_run0.bind (run row23860Orientation.signs 32 0x6031613063a9a375a5436042753264b0a64073a5a3957385a375a543a043a0726042753285b164b0813095b6a3957385a37580b44253a543a243753285b184b1b96084308130))).map Grid.toRows)
private def box23860_24_gram66_run32 : Option (Grid 12) := box23860_24_gram66_run32Rows.map Grid.ofRows
private theorem box23860_24_gram66_run32_eq : (box23860_24_gram66_run0.bind (run row23860Orientation.signs 32 0x6031613063a9a375a5436042753264b0a64073a5a3957385a375a543a043a0726042753285b164b0813095b6a3957385a37580b44253a543a243753285b184b1b96084308130)) = box23860_24_gram66_run32 := by decide +kernel

private def box23860_24_gram66_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_24_gram66_run32.bind (run row23860Orientation.signs 3 0x6031613063a9))).map Grid.toRows)
private def box23860_24_gram66_run64 : Option (Grid 12) := box23860_24_gram66_run64Rows.map Grid.ofRows
private theorem box23860_24_gram66_run64_eq : (box23860_24_gram66_run32.bind (run row23860Orientation.signs 3 0x6031613063a9)) = box23860_24_gram66_run64 := by decide +kernel

private theorem box23860_24_gram66_run : box23860_24_gram64_right.bind (run row23860Orientation.signs 67 0x6031613063a9a375a5436042753264b0a64073a5a3957385a375a543a043a0726042753285b164b0813095b6a3957385a37580b44253a543a243753285b184b1b96084308130431095b6a395738580b44253a5436042753243514251405164b0b960843061b5a395738580b495b34253a54395436042753285b184b154b142b1b351b251b051) = box23860_24_gram66_run64 :=
  run_from_eq row23860Orientation.signs 32 35 0x6031613063a9a375a5436042753264b0a64073a5a3957385a375a543a043a0726042753285b164b0813095b6a3957385a37580b44253a543a243753285b184b1b96084308130431095b6a395738580b44253a5436042753243514251405164b0b960843061b5a395738580b495b34253a54395436042753285b184b154b142b1b351b251b051 box23860_24_gram66_run0_eq (run_from_eq row23860Orientation.signs 32 3 0x6031613063a9a375a5436042753264b0a64073a5a3957385a375a543a043a0726042753285b164b0813095b6a3957385a37580b44253a543a243753285b184b1b96084308130 box23860_24_gram66_run32_eq (box23860_24_gram66_run64_eq))

def box23860_24_gram66 : Tree 12 := .close 67 0x6031613063a9a375a5436042753264b0a64073a5a3957385a375a543a043a0726042753285b164b0813095b6a3957385a37580b44253a543a243753285b184b1b96084308130431095b6a395738580b44253a5436042753243514251405164b0b960843061b5a395738580b495b34253a54395436042753285b184b154b142b1b351b251b051
private theorem box23860_24_gram66_checked : box23860_24_gram66.checkToFrom row23860Orientation.signs (fun _ => false) box23860_24_gram64_right = true :=
  Tree.checkToFrom_close_eq box23860_24_gram66_run (by decide +kernel)

def box23860_24_gram64 : Tree 12 := .split 40 0x7385a37263527532713221307120321095b673857053a243a3727532425164b0b9609460213032107385a243a3726052753242516540213032107385a5b4ba6464b0605270324351b051405121505310 1 11 (98205705078224) box23860_24_gram65 box23860_24_gram66
private theorem box23860_24_gram64_checked : box23860_24_gram64.checkToFrom row23860Orientation.signs (fun _ => false) box23860_24_gram63_left = true :=
  Tree.checkToFrom_split_eq box23860_24_gram64_run box23860_24_gram64_left_eq box23860_24_gram64_right_eq box23860_24_gram65_checked box23860_24_gram66_checked

private def box23860_24_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_24_gram63_right.bind (run row23860Orientation.signs 5 0xa5b47032321021505310))).map Grid.toRows)
private def box23860_24_gram67_run0 : Option (Grid 12) := box23860_24_gram67_run0Rows.map Grid.ofRows
private theorem box23860_24_gram67_run0_eq : (box23860_24_gram63_right.bind (run row23860Orientation.signs 5 0xa5b47032321021505310)) = box23860_24_gram67_run0 := by decide +kernel

private theorem box23860_24_gram67_run : box23860_24_gram63_right.bind (run row23860Orientation.signs 5 0xa5b47032321021505310) = box23860_24_gram67_run0 :=
  box23860_24_gram67_run0_eq

private def box23860_24_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_24_gram67_run0 0 0 1 11 (98205705078224) false).map Grid.toRows)
private def box23860_24_gram67_left : Option (Grid 12) := box23860_24_gram67_leftRows.map Grid.ofRows
private theorem box23860_24_gram67_left_eq : splitChild? row23860Orientation.signs box23860_24_gram67_run0 0 0 1 11 (98205705078224) false = box23860_24_gram67_left := by decide +kernel

private def box23860_24_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_24_gram67_run0 0 0 1 11 (98205705078224) true).map Grid.toRows)
private def box23860_24_gram67_right : Option (Grid 12) := box23860_24_gram67_rightRows.map Grid.ofRows
private theorem box23860_24_gram67_right_eq : splitChild? row23860Orientation.signs box23860_24_gram67_run0 0 0 1 11 (98205705078224) true = box23860_24_gram67_right := by decide +kernel

private def box23860_24_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_24_gram67_left.bind (run row23860Orientation.signs 16 0xa072a243a39494b0b960604264b042533240425343514051605285b154b1b051))).map Grid.toRows)
private def box23860_24_gram68_run0 : Option (Grid 12) := box23860_24_gram68_run0Rows.map Grid.ofRows
private theorem box23860_24_gram68_run0_eq : (box23860_24_gram67_left.bind (run row23860Orientation.signs 16 0xa072a243a39494b0b960604264b042533240425343514051605285b154b1b051)) = box23860_24_gram68_run0 := by decide +kernel

private theorem box23860_24_gram68_run : box23860_24_gram67_left.bind (run row23860Orientation.signs 16 0xa072a243a39494b0b960604264b042533240425343514051605285b154b1b051) = box23860_24_gram68_run0 :=
  box23860_24_gram68_run0_eq

private def box23860_24_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_24_gram68_run0 0 0 0 5 (182829999293878) false).map Grid.toRows)
private def box23860_24_gram68_left : Option (Grid 12) := box23860_24_gram68_leftRows.map Grid.ofRows
private theorem box23860_24_gram68_left_eq : splitChild? row23860Orientation.signs box23860_24_gram68_run0 0 0 0 5 (182829999293878) false = box23860_24_gram68_left := by decide +kernel

private def box23860_24_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_24_gram68_run0 0 0 0 5 (182829999293878) true).map Grid.toRows)
private def box23860_24_gram68_right : Option (Grid 12) := box23860_24_gram68_rightRows.map Grid.ofRows
private theorem box23860_24_gram68_right_eq : splitChild? row23860Orientation.signs box23860_24_gram68_run0 0 0 0 5 (182829999293878) true = box23860_24_gram68_right := by decide +kernel

private def box23860_24_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_24_gram68_left.bind (run row23860Orientation.signs 32 0x43a9a3b8a895a87598b395b3a543753294b0ba40a3b9a0b995b6a3957385a375a543a072753285b1b960ba40a39573858153a543a243a0726042753285b13210a395738542538153a5439543a2436052b35143514251b05140513250215095305310))).map Grid.toRows)
private def box23860_24_gram69_run0 : Option (Grid 12) := box23860_24_gram69_run0Rows.map Grid.ofRows
private theorem box23860_24_gram69_run0_eq : (box23860_24_gram68_left.bind (run row23860Orientation.signs 32 0x43a9a3b8a895a87598b395b3a543753294b0ba40a3b9a0b995b6a3957385a375a543a072753285b1b960ba40a39573858153a543a243a0726042753285b13210a395738542538153a5439543a2436052b35143514251b05140513250215095305310)) = box23860_24_gram69_run0 := by decide +kernel

private def box23860_24_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_24_gram69_run0.bind (run row23860Orientation.signs 17 0x43a9a3b8a895a87598b395b3a543753294b0ba40a3b9a0b995b6a3957385a375a543))).map Grid.toRows)
private def box23860_24_gram69_run32 : Option (Grid 12) := box23860_24_gram69_run32Rows.map Grid.ofRows
private theorem box23860_24_gram69_run32_eq : (box23860_24_gram69_run0.bind (run row23860Orientation.signs 17 0x43a9a3b8a895a87598b395b3a543753294b0ba40a3b9a0b995b6a3957385a375a543)) = box23860_24_gram69_run32 := by decide +kernel

private theorem box23860_24_gram69_run : box23860_24_gram68_left.bind (run row23860Orientation.signs 49 0x43a9a3b8a895a87598b395b3a543753294b0ba40a3b9a0b995b6a3957385a375a543a072753285b1b960ba40a39573858153a543a243a0726042753285b13210a395738542538153a5439543a2436052b35143514251b05140513250215095305310) = box23860_24_gram69_run32 :=
  run_from_eq row23860Orientation.signs 32 17 0x43a9a3b8a895a87598b395b3a543753294b0ba40a3b9a0b995b6a3957385a375a543a072753285b1b960ba40a39573858153a543a243a0726042753285b13210a395738542538153a5439543a2436052b35143514251b05140513250215095305310 box23860_24_gram69_run0_eq (box23860_24_gram69_run32_eq)

def box23860_24_gram69 : Tree 12 := .close 49 0x43a9a3b8a895a87598b395b3a543753294b0ba40a3b9a0b995b6a3957385a375a543a072753285b1b960ba40a39573858153a543a243a0726042753285b13210a395738542538153a5439543a2436052b35143514251b05140513250215095305310
private theorem box23860_24_gram69_checked : box23860_24_gram69.checkToFrom row23860Orientation.signs (fun _ => false) box23860_24_gram68_left = true :=
  Tree.checkToFrom_close_eq box23860_24_gram69_run (by decide +kernel)

private def box23860_24_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_24_gram68_right.bind (run row23860Orientation.signs 32 0x63a9a3b8a895a87598b395a3a54395437532a6b094a0b960ba406340a3b9a3b8a8957385a87598b395b3a543a043a0726042753264b0ba40a3b9a243a043a072ba40a3b9a3957385a5439543a243a072753294b0b960ba403210a3957385a5439543a243b3514351b0514051215095305310))).map Grid.toRows)
private def box23860_24_gram70_run0 : Option (Grid 12) := box23860_24_gram70_run0Rows.map Grid.ofRows
private theorem box23860_24_gram70_run0_eq : (box23860_24_gram68_right.bind (run row23860Orientation.signs 32 0x63a9a3b8a895a87598b395a3a54395437532a6b094a0b960ba406340a3b9a3b8a8957385a87598b395b3a543a043a0726042753264b0ba40a3b9a243a043a072ba40a3b9a3957385a5439543a243a072753294b0b960ba403210a3957385a5439543a243b3514351b0514051215095305310)) = box23860_24_gram70_run0 := by decide +kernel

private def box23860_24_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_24_gram70_run0.bind (run row23860Orientation.signs 25 0x63a9a3b8a895a87598b395a3a54395437532a6b094a0b960ba406340a3b9a3b8a8957385a87598b395b3a543a043a0726042))).map Grid.toRows)
private def box23860_24_gram70_run32 : Option (Grid 12) := box23860_24_gram70_run32Rows.map Grid.ofRows
private theorem box23860_24_gram70_run32_eq : (box23860_24_gram70_run0.bind (run row23860Orientation.signs 25 0x63a9a3b8a895a87598b395a3a54395437532a6b094a0b960ba406340a3b9a3b8a8957385a87598b395b3a543a043a0726042)) = box23860_24_gram70_run32 := by decide +kernel

private theorem box23860_24_gram70_run : box23860_24_gram68_right.bind (run row23860Orientation.signs 57 0x63a9a3b8a895a87598b395a3a54395437532a6b094a0b960ba406340a3b9a3b8a8957385a87598b395b3a543a043a0726042753264b0ba40a3b9a243a043a072ba40a3b9a3957385a5439543a243a072753294b0b960ba403210a3957385a5439543a243b3514351b0514051215095305310) = box23860_24_gram70_run32 :=
  run_from_eq row23860Orientation.signs 32 25 0x63a9a3b8a895a87598b395a3a54395437532a6b094a0b960ba406340a3b9a3b8a8957385a87598b395b3a543a043a0726042753264b0ba40a3b9a243a043a072ba40a3b9a3957385a5439543a243a072753294b0b960ba403210a3957385a5439543a243b3514351b0514051215095305310 box23860_24_gram70_run0_eq (box23860_24_gram70_run32_eq)

def box23860_24_gram70 : Tree 12 := .close 57 0x63a9a3b8a895a87598b395a3a54395437532a6b094a0b960ba406340a3b9a3b8a8957385a87598b395b3a543a043a0726042753264b0ba40a3b9a243a043a072ba40a3b9a3957385a5439543a243a072753294b0b960ba403210a3957385a5439543a243b3514351b0514051215095305310
private theorem box23860_24_gram70_checked : box23860_24_gram70.checkToFrom row23860Orientation.signs (fun _ => false) box23860_24_gram68_right = true :=
  Tree.checkToFrom_close_eq box23860_24_gram70_run (by decide +kernel)

def box23860_24_gram68 : Tree 12 := .split 16 0xa072a243a39494b0b960604264b042533240425343514051605285b154b1b051 0 5 (182829999293878) box23860_24_gram69 box23860_24_gram70
private theorem box23860_24_gram68_checked : box23860_24_gram68.checkToFrom row23860Orientation.signs (fun _ => false) box23860_24_gram67_left = true :=
  Tree.checkToFrom_split_eq box23860_24_gram68_run box23860_24_gram68_left_eq box23860_24_gram68_right_eq box23860_24_gram69_checked box23860_24_gram70_checked

private def box23860_24_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_24_gram67_right.bind (run row23860Orientation.signs 32 0xa3b9a0b99043a07294a0b960a2439043a07294a0ba40a340a3b9a243a043a072ba40a3b9a243a043a072ba40a3b9a396a243a0726042ba40a640a396a243a0726342a690a64063403240a0b9a3954253a543a243a072ba40a395a543a243a07295b6a394a243654194b0b960a394604294b064b061b0b96032404253705343514051b3107385605285b154b1b051))).map Grid.toRows)
private def box23860_24_gram71_run0 : Option (Grid 12) := box23860_24_gram71_run0Rows.map Grid.ofRows
private theorem box23860_24_gram71_run0_eq : (box23860_24_gram67_right.bind (run row23860Orientation.signs 32 0xa3b9a0b99043a07294a0b960a2439043a07294a0ba40a340a3b9a243a043a072ba40a3b9a243a043a072ba40a3b9a396a243a0726042ba40a640a396a243a0726342a690a64063403240a0b9a3954253a543a243a072ba40a395a543a243a07295b6a394a243654194b0b960a394604294b064b061b0b96032404253705343514051b3107385605285b154b1b051)) = box23860_24_gram71_run0 := by decide +kernel

private def box23860_24_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_24_gram71_run0.bind (run row23860Orientation.signs 32 0xa3b9a0b99043a07294a0b960a2439043a07294a0ba40a340a3b9a243a043a072ba40a3b9a243a043a072ba40a3b9a396a243a0726042ba40a640a396a243a0726342a690a64063403240a0b9a395))).map Grid.toRows)
private def box23860_24_gram71_run32 : Option (Grid 12) := box23860_24_gram71_run32Rows.map Grid.ofRows
private theorem box23860_24_gram71_run32_eq : (box23860_24_gram71_run0.bind (run row23860Orientation.signs 32 0xa3b9a0b99043a07294a0b960a2439043a07294a0ba40a340a3b9a243a043a072ba40a3b9a243a043a072ba40a3b9a396a243a0726042ba40a640a396a243a0726342a690a64063403240a0b9a395)) = box23860_24_gram71_run32 := by decide +kernel

private def box23860_24_gram71_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_24_gram71_run32.bind (run row23860Orientation.signs 7 0xa3b9a0b99043a07294a0b960a243))).map Grid.toRows)
private def box23860_24_gram71_run64 : Option (Grid 12) := box23860_24_gram71_run64Rows.map Grid.ofRows
private theorem box23860_24_gram71_run64_eq : (box23860_24_gram71_run32.bind (run row23860Orientation.signs 7 0xa3b9a0b99043a07294a0b960a243)) = box23860_24_gram71_run64 := by decide +kernel

private theorem box23860_24_gram71_run : box23860_24_gram67_right.bind (run row23860Orientation.signs 71 0xa3b9a0b99043a07294a0b960a2439043a07294a0ba40a340a3b9a243a043a072ba40a3b9a243a043a072ba40a3b9a396a243a0726042ba40a640a396a243a0726342a690a64063403240a0b9a3954253a543a243a072ba40a395a543a243a07295b6a394a243654194b0b960a394604294b064b061b0b96032404253705343514051b3107385605285b154b1b051) = box23860_24_gram71_run64 :=
  run_from_eq row23860Orientation.signs 32 39 0xa3b9a0b99043a07294a0b960a2439043a07294a0ba40a340a3b9a243a043a072ba40a3b9a243a043a072ba40a3b9a396a243a0726042ba40a640a396a243a0726342a690a64063403240a0b9a3954253a543a243a072ba40a395a543a243a07295b6a394a243654194b0b960a394604294b064b061b0b96032404253705343514051b3107385605285b154b1b051 box23860_24_gram71_run0_eq (run_from_eq row23860Orientation.signs 32 7 0xa3b9a0b99043a07294a0b960a2439043a07294a0ba40a340a3b9a243a043a072ba40a3b9a243a043a072ba40a3b9a396a243a0726042ba40a640a396a243a0726342a690a64063403240a0b9a395 box23860_24_gram71_run32_eq (box23860_24_gram71_run64_eq))

private def box23860_24_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_24_gram71_run64 0 0 0 5 (182829999293878) false).map Grid.toRows)
private def box23860_24_gram71_left : Option (Grid 12) := box23860_24_gram71_leftRows.map Grid.ofRows
private theorem box23860_24_gram71_left_eq : splitChild? row23860Orientation.signs box23860_24_gram71_run64 0 0 0 5 (182829999293878) false = box23860_24_gram71_left := by decide +kernel

private def box23860_24_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_24_gram71_run64 0 0 0 5 (182829999293878) true).map Grid.toRows)
private def box23860_24_gram71_right : Option (Grid 12) := box23860_24_gram71_rightRows.map Grid.ofRows
private theorem box23860_24_gram71_right_eq : splitChild? row23860Orientation.signs box23860_24_gram71_run64 0 0 0 5 (182829999293878) true = box23860_24_gram71_right := by decide +kernel

private def box23860_24_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_24_gram71_left.bind (run row23860Orientation.signs 16 0x63a9a3b8a895a87598b385b3a543954363527532b35143513250ba40a6405310))).map Grid.toRows)
private def box23860_24_gram72_run0 : Option (Grid 12) := box23860_24_gram72_run0Rows.map Grid.ofRows
private theorem box23860_24_gram72_run0_eq : (box23860_24_gram71_left.bind (run row23860Orientation.signs 16 0x63a9a3b8a895a87598b385b3a543954363527532b35143513250ba40a6405310)) = box23860_24_gram72_run0 := by decide +kernel

private theorem box23860_24_gram72_run : box23860_24_gram71_left.bind (run row23860Orientation.signs 16 0x63a9a3b8a895a87598b385b3a543954363527532b35143513250ba40a6405310) = box23860_24_gram72_run0 :=
  box23860_24_gram72_run0_eq

def box23860_24_gram72 : Tree 12 := .close 16 0x63a9a3b8a895a87598b385b3a543954363527532b35143513250ba40a6405310
private theorem box23860_24_gram72_checked : box23860_24_gram72.checkToFrom row23860Orientation.signs (fun _ => false) box23860_24_gram71_left = true :=
  Tree.checkToFrom_close_eq box23860_24_gram72_run (by decide +kernel)

private def box23860_24_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_24_gram71_right.bind (run row23860Orientation.signs 23 0x643063a9a3b8a895a87598b385b3a54395436042b35143514251405194b0b9a094a0ba90b9602150ba40a6405310))).map Grid.toRows)
private def box23860_24_gram73_run0 : Option (Grid 12) := box23860_24_gram73_run0Rows.map Grid.ofRows
private theorem box23860_24_gram73_run0_eq : (box23860_24_gram71_right.bind (run row23860Orientation.signs 23 0x643063a9a3b8a895a87598b385b3a54395436042b35143514251405194b0b9a094a0ba90b9602150ba40a6405310)) = box23860_24_gram73_run0 := by decide +kernel

private theorem box23860_24_gram73_run : box23860_24_gram71_right.bind (run row23860Orientation.signs 23 0x643063a9a3b8a895a87598b385b3a54395436042b35143514251405194b0b9a094a0ba90b9602150ba40a6405310) = box23860_24_gram73_run0 :=
  box23860_24_gram73_run0_eq

def box23860_24_gram73 : Tree 12 := .close 23 0x643063a9a3b8a895a87598b385b3a54395436042b35143514251405194b0b9a094a0ba90b9602150ba40a6405310
private theorem box23860_24_gram73_checked : box23860_24_gram73.checkToFrom row23860Orientation.signs (fun _ => false) box23860_24_gram71_right = true :=
  Tree.checkToFrom_close_eq box23860_24_gram73_run (by decide +kernel)

def box23860_24_gram71 : Tree 12 := .split 71 0xa3b9a0b99043a07294a0b960a2439043a07294a0ba40a340a3b9a243a043a072ba40a3b9a243a043a072ba40a3b9a396a243a0726042ba40a640a396a243a0726342a690a64063403240a0b9a3954253a543a243a072ba40a395a543a243a07295b6a394a243654194b0b960a394604294b064b061b0b96032404253705343514051b3107385605285b154b1b051 0 5 (182829999293878) box23860_24_gram72 box23860_24_gram73
private theorem box23860_24_gram71_checked : box23860_24_gram71.checkToFrom row23860Orientation.signs (fun _ => false) box23860_24_gram67_right = true :=
  Tree.checkToFrom_split_eq box23860_24_gram71_run box23860_24_gram71_left_eq box23860_24_gram71_right_eq box23860_24_gram72_checked box23860_24_gram73_checked

def box23860_24_gram67 : Tree 12 := .split 5 0xa5b47032321021505310 1 11 (98205705078224) box23860_24_gram68 box23860_24_gram71
private theorem box23860_24_gram67_checked : box23860_24_gram67.checkToFrom row23860Orientation.signs (fun _ => false) box23860_24_gram63_right = true :=
  Tree.checkToFrom_split_eq box23860_24_gram67_run box23860_24_gram67_left_eq box23860_24_gram67_right_eq box23860_24_gram68_checked box23860_24_gram71_checked

def box23860_24_gram63 : Tree 12 := .split 4 0x43108451405154b1 0 5 (177714832757619) box23860_24_gram64 box23860_24_gram67
theorem box23860_24_gram63_checked : box23860_24_gram63.checkToFrom row23860Orientation.signs (fun _ => false) box23860_24_gram62_left = true :=
  Tree.checkToFrom_split_eq box23860_24_gram63_run box23860_24_gram63_left_eq box23860_24_gram63_right_eq box23860_24_gram64_checked box23860_24_gram67_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
