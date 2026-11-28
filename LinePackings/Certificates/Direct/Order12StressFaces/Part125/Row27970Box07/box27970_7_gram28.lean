module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box07.Bounds

/-! # Gram checks for row 27970 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27970_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_7_gram12_right.bind (run row27970Orientation.signs 2 0xb781b451))).map Grid.toRows)
private def box27970_7_gram28_run0 : Option (Grid 12) := box27970_7_gram28_run0Rows.map Grid.ofRows
private theorem box27970_7_gram28_run0_eq : (box27970_7_gram12_right.bind (run row27970Orientation.signs 2 0xb781b451)) = box27970_7_gram28_run0 := by decide +kernel

private theorem box27970_7_gram28_run : box27970_7_gram12_right.bind (run row27970Orientation.signs 2 0xb781b451) = box27970_7_gram28_run0 :=
  box27970_7_gram28_run0_eq

private def box27970_7_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_7_gram28_run0 0 0 3 11 (-137144582048528) false).map Grid.toRows)
private def box27970_7_gram28_left : Option (Grid 12) := box27970_7_gram28_leftRows.map Grid.ofRows
private theorem box27970_7_gram28_left_eq : splitChild? row27970Orientation.signs box27970_7_gram28_run0 0 0 3 11 (-137144582048528) false = box27970_7_gram28_left := by decide +kernel

private def box27970_7_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_7_gram28_run0 0 0 3 11 (-137144582048528) true).map Grid.toRows)
private def box27970_7_gram28_right : Option (Grid 12) := box27970_7_gram28_rightRows.map Grid.ofRows
private theorem box27970_7_gram28_right_eq : splitChild? row27970Orientation.signs box27970_7_gram28_run0 0 0 3 11 (-137144582048528) true = box27970_7_gram28_right := by decide +kernel

private def box27970_7_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_7_gram28_left.bind (run row27970Orientation.signs 18 0xa395534163b973b843b8b08384b18091b78181939683918363b997b863b498b391b343b1))).map Grid.toRows)
private def box27970_7_gram29_run0 : Option (Grid 12) := box27970_7_gram29_run0Rows.map Grid.ofRows
private theorem box27970_7_gram29_run0_eq : (box27970_7_gram28_left.bind (run row27970Orientation.signs 18 0xa395534163b973b843b8b08384b18091b78181939683918363b997b863b498b391b343b1)) = box27970_7_gram29_run0 := by decide +kernel

private theorem box27970_7_gram29_run : box27970_7_gram28_left.bind (run row27970Orientation.signs 18 0xa395534163b973b843b8b08384b18091b78181939683918363b997b863b498b391b343b1) = box27970_7_gram29_run0 :=
  box27970_7_gram29_run0_eq

private def box27970_7_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_7_gram29_run0 0 0 1 11 (66359315458076) false).map Grid.toRows)
private def box27970_7_gram29_left : Option (Grid 12) := box27970_7_gram29_leftRows.map Grid.ofRows
private theorem box27970_7_gram29_left_eq : splitChild? row27970Orientation.signs box27970_7_gram29_run0 0 0 1 11 (66359315458076) false = box27970_7_gram29_left := by decide +kernel

private def box27970_7_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_7_gram29_run0 0 0 1 11 (66359315458076) true).map Grid.toRows)
private def box27970_7_gram29_right : Option (Grid 12) := box27970_7_gram29_rightRows.map Grid.ofRows
private theorem box27970_7_gram29_right_eq : splitChild? row27970Orientation.signs box27970_7_gram29_run0 0 0 1 11 (66359315458076) true = box27970_7_gram29_right := by decide +kernel

private def box27970_7_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_7_gram29_left.bind (run row27970Orientation.signs 32 0x32a6b0a350a3a0539053a062a2b1b261ba9021303210a3b932a6a1b4ba7450a3ba9360b2a062a2b1a791b26121303210a3b932a6a1b4ba74ba93a25360b2a791a1b02130a3b9b2a632a697a4ba74a253a053a791a1b0a3b997a4ba74a053a062a791a1b0a3b997a4ba74a253a053a062a791a1b0a3b961b497a4ba745273a253a05360b2a06264b1a791b261a1b0a3b973b875b461b497a4ba7461b360835273a753a253a05360b2a06264b1b7819781b26194b0a3b963b973b875b461b4ba7461b381939683918360835273a25360b264b150b140b1a791b7819781a3b963b952b697a4a194ba74b27498b365b391b361b3819396839183b083a7919781b341534194b042b063b943b896b463b497a4a19498b391b3b083527343b140b1b341534194b0a74043b875b470b4b083a05384b143b180b150b140b1b781b451b031))).map Grid.toRows)
private def box27970_7_gram30_run0 : Option (Grid 12) := box27970_7_gram30_run0Rows.map Grid.ofRows
private theorem box27970_7_gram30_run0_eq : (box27970_7_gram29_left.bind (run row27970Orientation.signs 32 0x32a6b0a350a3a0539053a062a2b1b261ba9021303210a3b932a6a1b4ba7450a3ba9360b2a062a2b1a791b26121303210a3b932a6a1b4ba74ba93a25360b2a791a1b02130a3b9b2a632a697a4ba74a253a053a791a1b0a3b997a4ba74a053a062a791a1b0a3b997a4ba74a253a053a062a791a1b0a3b961b497a4ba745273a253a05360b2a06264b1a791b261a1b0a3b973b875b461b497a4ba7461b360835273a753a253a05360b2a06264b1b7819781b26194b0a3b963b973b875b461b4ba7461b381939683918360835273a25360b264b150b140b1a791b7819781a3b963b952b697a4a194ba74b27498b365b391b361b3819396839183b083a7919781b341534194b042b063b943b896b463b497a4a19498b391b3b083527343b140b1b341534194b0a74043b875b470b4b083a05384b143b180b150b140b1b781b451b031)) = box27970_7_gram30_run0 := by decide +kernel

private def box27970_7_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_7_gram30_run0.bind (run row27970Orientation.signs 32 0x32a6b0a350a3a0539053a062a2b1b261ba9021303210a3b932a6a1b4ba7450a3ba9360b2a062a2b1a791b26121303210a3b932a6a1b4ba74ba93a25360b2a791a1b02130a3b9b2a632a697a4ba74a253a053a791a1b0a3b997a4ba74a053a062a791a1b0a3b997a4ba74a253a053a062a791a1b0a3b961b497a4ba745273a253a05360b2a06264b1a791b261a1b0a3b973b875b461b497a4ba7461b360835273a753a253a05360b2a06264b1b7819781b26194b0a3b963b973b875b461b4ba7461b381939683918360835273a25360b264b150b140b1a791b7819781a3b963b952b697a4a194ba74b27498b365b391b361b3819396839183b083a7919781b341))).map Grid.toRows)
private def box27970_7_gram30_run32 : Option (Grid 12) := box27970_7_gram30_run32Rows.map Grid.ofRows
private theorem box27970_7_gram30_run32_eq : (box27970_7_gram30_run0.bind (run row27970Orientation.signs 32 0x32a6b0a350a3a0539053a062a2b1b261ba9021303210a3b932a6a1b4ba7450a3ba9360b2a062a2b1a791b26121303210a3b932a6a1b4ba74ba93a25360b2a791a1b02130a3b9b2a632a697a4ba74a253a053a791a1b0a3b997a4ba74a053a062a791a1b0a3b997a4ba74a253a053a062a791a1b0a3b961b497a4ba745273a253a05360b2a06264b1a791b261a1b0a3b973b875b461b497a4ba7461b360835273a753a253a05360b2a06264b1b7819781b26194b0a3b963b973b875b461b4ba7461b381939683918360835273a25360b264b150b140b1a791b7819781a3b963b952b697a4a194ba74b27498b365b391b361b3819396839183b083a7919781b341)) = box27970_7_gram30_run32 := by decide +kernel

private def box27970_7_gram30_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_7_gram30_run32.bind (run row27970Orientation.signs 32 0x32a6b0a350a3a0539053a062a2b1b261ba9021303210a3b932a6a1b4ba7450a3ba9360b2a062a2b1a791b26121303210a3b932a6a1b4ba74ba93a25360b2a791a1b02130a3b9b2a632a697a4ba74a253a053a791a1b0a3b997a4ba74a053a062a791a1b0a3b997a4ba74a253a053a062a791a1b0a3b961b497a4ba745273a253a05360b2a06264b1a791b261a1b0a3b973b875b461b497a4ba7461b360835273a753a253a05360b2a06264b1b7819781b26194b0a3b963b973b875b461b4ba74))).map Grid.toRows)
private def box27970_7_gram30_run64 : Option (Grid 12) := box27970_7_gram30_run64Rows.map Grid.ofRows
private theorem box27970_7_gram30_run64_eq : (box27970_7_gram30_run32.bind (run row27970Orientation.signs 32 0x32a6b0a350a3a0539053a062a2b1b261ba9021303210a3b932a6a1b4ba7450a3ba9360b2a062a2b1a791b26121303210a3b932a6a1b4ba74ba93a25360b2a791a1b02130a3b9b2a632a697a4ba74a253a053a791a1b0a3b997a4ba74a053a062a791a1b0a3b997a4ba74a253a053a062a791a1b0a3b961b497a4ba745273a253a05360b2a06264b1a791b261a1b0a3b973b875b461b497a4ba7461b360835273a753a253a05360b2a06264b1b7819781b26194b0a3b963b973b875b461b4ba74)) = box27970_7_gram30_run64 := by decide +kernel

private def box27970_7_gram30_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_7_gram30_run64.bind (run row27970Orientation.signs 32 0x32a6b0a350a3a0539053a062a2b1b261ba9021303210a3b932a6a1b4ba7450a3ba9360b2a062a2b1a791b26121303210a3b932a6a1b4ba74ba93a25360b2a791a1b02130a3b9b2a632a697a4ba74a253a053a791a1b0a3b997a4ba74a053a062a791a1b0a3b997a4ba74a253a053a062a791a1b0a3b961b497a4ba745273a253))).map Grid.toRows)
private def box27970_7_gram30_run96 : Option (Grid 12) := box27970_7_gram30_run96Rows.map Grid.ofRows
private theorem box27970_7_gram30_run96_eq : (box27970_7_gram30_run64.bind (run row27970Orientation.signs 32 0x32a6b0a350a3a0539053a062a2b1b261ba9021303210a3b932a6a1b4ba7450a3ba9360b2a062a2b1a791b26121303210a3b932a6a1b4ba74ba93a25360b2a791a1b02130a3b9b2a632a697a4ba74a253a053a791a1b0a3b997a4ba74a053a062a791a1b0a3b997a4ba74a253a053a062a791a1b0a3b961b497a4ba745273a253)) = box27970_7_gram30_run96 := by decide +kernel

private def box27970_7_gram30_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_7_gram30_run96.bind (run row27970Orientation.signs 32 0x32a6b0a350a3a0539053a062a2b1b261ba9021303210a3b932a6a1b4ba7450a3ba9360b2a062a2b1a791b26121303210a3b932a6a1b4ba74ba93a25360b2a791))).map Grid.toRows)
private def box27970_7_gram30_run128 : Option (Grid 12) := box27970_7_gram30_run128Rows.map Grid.ofRows
private theorem box27970_7_gram30_run128_eq : (box27970_7_gram30_run96.bind (run row27970Orientation.signs 32 0x32a6b0a350a3a0539053a062a2b1b261ba9021303210a3b932a6a1b4ba7450a3ba9360b2a062a2b1a791b26121303210a3b932a6a1b4ba74ba93a25360b2a791)) = box27970_7_gram30_run128 := by decide +kernel

private theorem box27970_7_gram30_run : box27970_7_gram29_left.bind (run row27970Orientation.signs 160 0x32a6b0a350a3a0539053a062a2b1b261ba9021303210a3b932a6a1b4ba7450a3ba9360b2a062a2b1a791b26121303210a3b932a6a1b4ba74ba93a25360b2a791a1b02130a3b9b2a632a697a4ba74a253a053a791a1b0a3b997a4ba74a053a062a791a1b0a3b997a4ba74a253a053a062a791a1b0a3b961b497a4ba745273a253a05360b2a06264b1a791b261a1b0a3b973b875b461b497a4ba7461b360835273a753a253a05360b2a06264b1b7819781b26194b0a3b963b973b875b461b4ba7461b381939683918360835273a25360b264b150b140b1a791b7819781a3b963b952b697a4a194ba74b27498b365b391b361b3819396839183b083a7919781b341534194b042b063b943b896b463b497a4a19498b391b3b083527343b140b1b341534194b0a74043b875b470b4b083a05384b143b180b150b140b1b781b451b031) = box27970_7_gram30_run128 :=
  run_from_eq row27970Orientation.signs 32 128 0x32a6b0a350a3a0539053a062a2b1b261ba9021303210a3b932a6a1b4ba7450a3ba9360b2a062a2b1a791b26121303210a3b932a6a1b4ba74ba93a25360b2a791a1b02130a3b9b2a632a697a4ba74a253a053a791a1b0a3b997a4ba74a053a062a791a1b0a3b997a4ba74a253a053a062a791a1b0a3b961b497a4ba745273a253a05360b2a06264b1a791b261a1b0a3b973b875b461b497a4ba7461b360835273a753a253a05360b2a06264b1b7819781b26194b0a3b963b973b875b461b4ba7461b381939683918360835273a25360b264b150b140b1a791b7819781a3b963b952b697a4a194ba74b27498b365b391b361b3819396839183b083a7919781b341534194b042b063b943b896b463b497a4a19498b391b3b083527343b140b1b341534194b0a74043b875b470b4b083a05384b143b180b150b140b1b781b451b031 box27970_7_gram30_run0_eq (run_from_eq row27970Orientation.signs 32 96 0x32a6b0a350a3a0539053a062a2b1b261ba9021303210a3b932a6a1b4ba7450a3ba9360b2a062a2b1a791b26121303210a3b932a6a1b4ba74ba93a25360b2a791a1b02130a3b9b2a632a697a4ba74a253a053a791a1b0a3b997a4ba74a053a062a791a1b0a3b997a4ba74a253a053a062a791a1b0a3b961b497a4ba745273a253a05360b2a06264b1a791b261a1b0a3b973b875b461b497a4ba7461b360835273a753a253a05360b2a06264b1b7819781b26194b0a3b963b973b875b461b4ba7461b381939683918360835273a25360b264b150b140b1a791b7819781a3b963b952b697a4a194ba74b27498b365b391b361b3819396839183b083a7919781b341 box27970_7_gram30_run32_eq (run_from_eq row27970Orientation.signs 32 64 0x32a6b0a350a3a0539053a062a2b1b261ba9021303210a3b932a6a1b4ba7450a3ba9360b2a062a2b1a791b26121303210a3b932a6a1b4ba74ba93a25360b2a791a1b02130a3b9b2a632a697a4ba74a253a053a791a1b0a3b997a4ba74a053a062a791a1b0a3b997a4ba74a253a053a062a791a1b0a3b961b497a4ba745273a253a05360b2a06264b1a791b261a1b0a3b973b875b461b497a4ba7461b360835273a753a253a05360b2a06264b1b7819781b26194b0a3b963b973b875b461b4ba74 box27970_7_gram30_run64_eq (run_from_eq row27970Orientation.signs 32 32 0x32a6b0a350a3a0539053a062a2b1b261ba9021303210a3b932a6a1b4ba7450a3ba9360b2a062a2b1a791b26121303210a3b932a6a1b4ba74ba93a25360b2a791a1b02130a3b9b2a632a697a4ba74a253a053a791a1b0a3b997a4ba74a053a062a791a1b0a3b997a4ba74a253a053a062a791a1b0a3b961b497a4ba745273a253 box27970_7_gram30_run96_eq (box27970_7_gram30_run128_eq))))

private def box27970_7_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_7_gram30_run128 0 0 3 11 (-147041362780938) false).map Grid.toRows)
private def box27970_7_gram30_left : Option (Grid 12) := box27970_7_gram30_leftRows.map Grid.ofRows
private theorem box27970_7_gram30_left_eq : splitChild? row27970Orientation.signs box27970_7_gram30_run128 0 0 3 11 (-147041362780938) false = box27970_7_gram30_left := by decide +kernel

private def box27970_7_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_7_gram30_run128 0 0 3 11 (-147041362780938) true).map Grid.toRows)
private def box27970_7_gram30_right : Option (Grid 12) := box27970_7_gram30_rightRows.map Grid.ofRows
private theorem box27970_7_gram30_right_eq : splitChild? row27970Orientation.signs box27970_7_gram30_run128 0 0 3 11 (-147041362780938) true = box27970_7_gram30_right := by decide +kernel

private def box27970_7_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_7_gram30_left.bind (run row27970Orientation.signs 10 0x52b0b2a052a0ba90ba40a540a530a23052303210))).map Grid.toRows)
private def box27970_7_gram31_run0 : Option (Grid 12) := box27970_7_gram31_run0Rows.map Grid.ofRows
private theorem box27970_7_gram31_run0_eq : (box27970_7_gram30_left.bind (run row27970Orientation.signs 10 0x52b0b2a052a0ba90ba40a540a530a23052303210)) = box27970_7_gram31_run0 := by decide +kernel

private theorem box27970_7_gram31_run : box27970_7_gram30_left.bind (run row27970Orientation.signs 10 0x52b0b2a052a0ba90ba40a540a530a23052303210) = box27970_7_gram31_run0 :=
  box27970_7_gram31_run0_eq

def box27970_7_gram31 : Tree 12 := .close 10 0x52b0b2a052a0ba90ba40a540a530a23052303210
private theorem box27970_7_gram31_checked : box27970_7_gram31.checkToFrom row27970Orientation.signs (fun _ => false) box27970_7_gram30_left = true :=
  Tree.checkToFrom_close_eq box27970_7_gram31_run (by decide +kernel)

private def box27970_7_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_7_gram30_right.bind (run row27970Orientation.signs 10 0x52b0b2a052a0ba90ba40a540a530a23052303210))).map Grid.toRows)
private def box27970_7_gram32_run0 : Option (Grid 12) := box27970_7_gram32_run0Rows.map Grid.ofRows
private theorem box27970_7_gram32_run0_eq : (box27970_7_gram30_right.bind (run row27970Orientation.signs 10 0x52b0b2a052a0ba90ba40a540a530a23052303210)) = box27970_7_gram32_run0 := by decide +kernel

private theorem box27970_7_gram32_run : box27970_7_gram30_right.bind (run row27970Orientation.signs 10 0x52b0b2a052a0ba90ba40a540a530a23052303210) = box27970_7_gram32_run0 :=
  box27970_7_gram32_run0_eq

def box27970_7_gram32 : Tree 12 := .close 10 0x52b0b2a052a0ba90ba40a540a530a23052303210
private theorem box27970_7_gram32_checked : box27970_7_gram32.checkToFrom row27970Orientation.signs (fun _ => false) box27970_7_gram30_right = true :=
  Tree.checkToFrom_close_eq box27970_7_gram32_run (by decide +kernel)

def box27970_7_gram30 : Tree 12 := .split 160 0x32a6b0a350a3a0539053a062a2b1b261ba9021303210a3b932a6a1b4ba7450a3ba9360b2a062a2b1a791b26121303210a3b932a6a1b4ba74ba93a25360b2a791a1b02130a3b9b2a632a697a4ba74a253a053a791a1b0a3b997a4ba74a053a062a791a1b0a3b997a4ba74a253a053a062a791a1b0a3b961b497a4ba745273a253a05360b2a06264b1a791b261a1b0a3b973b875b461b497a4ba7461b360835273a753a253a05360b2a06264b1b7819781b26194b0a3b963b973b875b461b4ba7461b381939683918360835273a25360b264b150b140b1a791b7819781a3b963b952b697a4a194ba74b27498b365b391b361b3819396839183b083a7919781b341534194b042b063b943b896b463b497a4a19498b391b3b083527343b140b1b341534194b0a74043b875b470b4b083a05384b143b180b150b140b1b781b451b031 3 11 (-147041362780938) box27970_7_gram31 box27970_7_gram32
private theorem box27970_7_gram30_checked : box27970_7_gram30.checkToFrom row27970Orientation.signs (fun _ => false) box27970_7_gram29_left = true :=
  Tree.checkToFrom_split_eq box27970_7_gram30_run box27970_7_gram30_left_eq box27970_7_gram30_right_eq box27970_7_gram31_checked box27970_7_gram32_checked

private def box27970_7_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_7_gram29_right.bind (run row27970Orientation.signs 23 0xa062a2b1ba91b2602130321060b9a195a09591b321b390b3ba939683b083a14360b243b180b150b1b451b341b031))).map Grid.toRows)
private def box27970_7_gram33_run0 : Option (Grid 12) := box27970_7_gram33_run0Rows.map Grid.ofRows
private theorem box27970_7_gram33_run0_eq : (box27970_7_gram29_right.bind (run row27970Orientation.signs 23 0xa062a2b1ba91b2602130321060b9a195a09591b321b390b3ba939683b083a14360b243b180b150b1b451b341b031)) = box27970_7_gram33_run0 := by decide +kernel

private theorem box27970_7_gram33_run : box27970_7_gram29_right.bind (run row27970Orientation.signs 23 0xa062a2b1ba91b2602130321060b9a195a09591b321b390b3ba939683b083a14360b243b180b150b1b451b341b031) = box27970_7_gram33_run0 :=
  box27970_7_gram33_run0_eq

def box27970_7_gram33 : Tree 12 := .close 23 0xa062a2b1ba91b2602130321060b9a195a09591b321b390b3ba939683b083a14360b243b180b150b1b451b341b031
private theorem box27970_7_gram33_checked : box27970_7_gram33.checkToFrom row27970Orientation.signs (fun _ => false) box27970_7_gram29_right = true :=
  Tree.checkToFrom_close_eq box27970_7_gram33_run (by decide +kernel)

def box27970_7_gram29 : Tree 12 := .split 18 0xa395534163b973b843b8b08384b18091b78181939683918363b997b863b498b391b343b1 1 11 (66359315458076) box27970_7_gram30 box27970_7_gram33
private theorem box27970_7_gram29_checked : box27970_7_gram29.checkToFrom row27970Orientation.signs (fun _ => false) box27970_7_gram28_left = true :=
  Tree.checkToFrom_split_eq box27970_7_gram29_run box27970_7_gram29_left_eq box27970_7_gram29_right_eq box27970_7_gram30_checked box27970_7_gram33_checked

private def box27970_7_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_7_gram28_right.bind (run row27970Orientation.signs 2 0xa89398b3))).map Grid.toRows)
private def box27970_7_gram34_run0 : Option (Grid 12) := box27970_7_gram34_run0Rows.map Grid.ofRows
private theorem box27970_7_gram34_run0_eq : (box27970_7_gram28_right.bind (run row27970Orientation.signs 2 0xa89398b3)) = box27970_7_gram34_run0 := by decide +kernel

private theorem box27970_7_gram34_run : box27970_7_gram28_right.bind (run row27970Orientation.signs 2 0xa89398b3) = box27970_7_gram34_run0 :=
  box27970_7_gram34_run0_eq

private def box27970_7_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_7_gram34_run0 0 0 1 11 (66359315458076) false).map Grid.toRows)
private def box27970_7_gram34_left : Option (Grid 12) := box27970_7_gram34_leftRows.map Grid.ofRows
private theorem box27970_7_gram34_left_eq : splitChild? row27970Orientation.signs box27970_7_gram34_run0 0 0 1 11 (66359315458076) false = box27970_7_gram34_left := by decide +kernel

private def box27970_7_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_7_gram34_run0 0 0 1 11 (66359315458076) true).map Grid.toRows)
private def box27970_7_gram34_right : Option (Grid 12) := box27970_7_gram34_rightRows.map Grid.ofRows
private theorem box27970_7_gram34_right_eq : splitChild? row27970Orientation.signs box27970_7_gram34_run0 0 0 1 11 (66359315458076) true = box27970_7_gram34_right := by decide +kernel

private def box27970_7_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_7_gram34_left.bind (run row27970Orientation.signs 4 0xb08343b875b4b451))).map Grid.toRows)
private def box27970_7_gram35_run0 : Option (Grid 12) := box27970_7_gram35_run0Rows.map Grid.ofRows
private theorem box27970_7_gram35_run0_eq : (box27970_7_gram34_left.bind (run row27970Orientation.signs 4 0xb08343b875b4b451)) = box27970_7_gram35_run0 := by decide +kernel

private theorem box27970_7_gram35_run : box27970_7_gram34_left.bind (run row27970Orientation.signs 4 0xb08343b875b4b451) = box27970_7_gram35_run0 :=
  box27970_7_gram35_run0_eq

private def box27970_7_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_7_gram35_run0 0 0 3 11 (-125544783990953) false).map Grid.toRows)
private def box27970_7_gram35_left : Option (Grid 12) := box27970_7_gram35_leftRows.map Grid.ofRows
private theorem box27970_7_gram35_left_eq : splitChild? row27970Orientation.signs box27970_7_gram35_run0 0 0 3 11 (-125544783990953) false = box27970_7_gram35_left := by decide +kernel

private def box27970_7_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_7_gram35_run0 0 0 3 11 (-125544783990953) true).map Grid.toRows)
private def box27970_7_gram35_right : Option (Grid 12) := box27970_7_gram35_rightRows.map Grid.ofRows
private theorem box27970_7_gram35_right_eq : splitChild? row27970Orientation.signs box27970_7_gram35_run0 0 0 3 11 (-125544783990953) true = box27970_7_gram35_right := by decide +kernel

private def box27970_7_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_7_gram35_left.bind (run row27970Orientation.signs 11 0x61b3b083809163b99683918363b943b863b498b391b3))).map Grid.toRows)
private def box27970_7_gram36_run0 : Option (Grid 12) := box27970_7_gram36_run0Rows.map Grid.ofRows
private theorem box27970_7_gram36_run0_eq : (box27970_7_gram35_left.bind (run row27970Orientation.signs 11 0x61b3b083809163b99683918363b943b863b498b391b3)) = box27970_7_gram36_run0 := by decide +kernel

private theorem box27970_7_gram36_run : box27970_7_gram35_left.bind (run row27970Orientation.signs 11 0x61b3b083809163b99683918363b943b863b498b391b3) = box27970_7_gram36_run0 :=
  box27970_7_gram36_run0_eq

private def box27970_7_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_7_gram36_run0 0 0 1 11 (58823863127193) false).map Grid.toRows)
private def box27970_7_gram36_left : Option (Grid 12) := box27970_7_gram36_leftRows.map Grid.ofRows
private theorem box27970_7_gram36_left_eq : splitChild? row27970Orientation.signs box27970_7_gram36_run0 0 0 1 11 (58823863127193) false = box27970_7_gram36_left := by decide +kernel

private def box27970_7_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_7_gram36_run0 0 0 1 11 (58823863127193) true).map Grid.toRows)
private def box27970_7_gram36_right : Option (Grid 12) := box27970_7_gram36_rightRows.map Grid.ofRows
private theorem box27970_7_gram36_right_eq : splitChild? row27970Orientation.signs box27970_7_gram36_run0 0 0 1 11 (58823863127193) true = box27970_7_gram36_right := by decide +kernel

private def box27970_7_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_7_gram36_left.bind (run row27970Orientation.signs 25 0x40a9a0b6ba74a753607276b153b170b1b781534194b0a3b973b871b461b481b39083ba4364b143b180b140b1b781b451b031))).map Grid.toRows)
private def box27970_7_gram37_run0 : Option (Grid 12) := box27970_7_gram37_run0Rows.map Grid.ofRows
private theorem box27970_7_gram37_run0_eq : (box27970_7_gram36_left.bind (run row27970Orientation.signs 25 0x40a9a0b6ba74a753607276b153b170b1b781534194b0a3b973b871b461b481b39083ba4364b143b180b140b1b781b451b031)) = box27970_7_gram37_run0 := by decide +kernel

private theorem box27970_7_gram37_run : box27970_7_gram36_left.bind (run row27970Orientation.signs 25 0x40a9a0b6ba74a753607276b153b170b1b781534194b0a3b973b871b461b481b39083ba4364b143b180b140b1b781b451b031) = box27970_7_gram37_run0 :=
  box27970_7_gram37_run0_eq

def box27970_7_gram37 : Tree 12 := .close 25 0x40a9a0b6ba74a753607276b153b170b1b781534194b0a3b973b871b461b481b39083ba4364b143b180b140b1b781b451b031
private theorem box27970_7_gram37_checked : box27970_7_gram37.checkToFrom row27970Orientation.signs (fun _ => false) box27970_7_gram36_left = true :=
  Tree.checkToFrom_close_eq box27970_7_gram37_run (by decide +kernel)

private def box27970_7_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_7_gram36_right.bind (run row27970Orientation.signs 32 0x541040a990a450a3a062a281827194b02130a3b960b932a6a194ba74a8939083a863a25360b2a791b26194b03250a3b952b697a4ba7465b361b3527350b140b1a791978163b973b875b471b461b497a4a1949683b083534194b0a74063b491b380b3b0839083a05343b180b170b150b140b1b781b451b031))).map Grid.toRows)
private def box27970_7_gram38_run0 : Option (Grid 12) := box27970_7_gram38_run0Rows.map Grid.ofRows
private theorem box27970_7_gram38_run0_eq : (box27970_7_gram36_right.bind (run row27970Orientation.signs 32 0x541040a990a450a3a062a281827194b02130a3b960b932a6a194ba74a8939083a863a25360b2a791b26194b03250a3b952b697a4ba7465b361b3527350b140b1a791978163b973b875b471b461b497a4a1949683b083534194b0a74063b491b380b3b0839083a05343b180b170b150b140b1b781b451b031)) = box27970_7_gram38_run0 := by decide +kernel

private def box27970_7_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_7_gram38_run0.bind (run row27970Orientation.signs 28 0x541040a990a450a3a062a281827194b02130a3b960b932a6a194ba74a8939083a863a25360b2a791b26194b03250a3b952b697a4ba7465b3))).map Grid.toRows)
private def box27970_7_gram38_run32 : Option (Grid 12) := box27970_7_gram38_run32Rows.map Grid.ofRows
private theorem box27970_7_gram38_run32_eq : (box27970_7_gram38_run0.bind (run row27970Orientation.signs 28 0x541040a990a450a3a062a281827194b02130a3b960b932a6a194ba74a8939083a863a25360b2a791b26194b03250a3b952b697a4ba7465b3)) = box27970_7_gram38_run32 := by decide +kernel

private theorem box27970_7_gram38_run : box27970_7_gram36_right.bind (run row27970Orientation.signs 60 0x541040a990a450a3a062a281827194b02130a3b960b932a6a194ba74a8939083a863a25360b2a791b26194b03250a3b952b697a4ba7465b361b3527350b140b1a791978163b973b875b471b461b497a4a1949683b083534194b0a74063b491b380b3b0839083a05343b180b170b150b140b1b781b451b031) = box27970_7_gram38_run32 :=
  run_from_eq row27970Orientation.signs 32 28 0x541040a990a450a3a062a281827194b02130a3b960b932a6a194ba74a8939083a863a25360b2a791b26194b03250a3b952b697a4ba7465b361b3527350b140b1a791978163b973b875b471b461b497a4a1949683b083534194b0a74063b491b380b3b0839083a05343b180b170b150b140b1b781b451b031 box27970_7_gram38_run0_eq (box27970_7_gram38_run32_eq)

def box27970_7_gram38 : Tree 12 := .close 60 0x541040a990a450a3a062a281827194b02130a3b960b932a6a194ba74a8939083a863a25360b2a791b26194b03250a3b952b697a4ba7465b361b3527350b140b1a791978163b973b875b471b461b497a4a1949683b083534194b0a74063b491b380b3b0839083a05343b180b170b150b140b1b781b451b031
private theorem box27970_7_gram38_checked : box27970_7_gram38.checkToFrom row27970Orientation.signs (fun _ => false) box27970_7_gram36_right = true :=
  Tree.checkToFrom_close_eq box27970_7_gram38_run (by decide +kernel)

def box27970_7_gram36 : Tree 12 := .split 11 0x61b3b083809163b99683918363b943b863b498b391b3 1 11 (58823863127193) box27970_7_gram37 box27970_7_gram38
private theorem box27970_7_gram36_checked : box27970_7_gram36.checkToFrom row27970Orientation.signs (fun _ => false) box27970_7_gram35_left = true :=
  Tree.checkToFrom_split_eq box27970_7_gram36_run box27970_7_gram36_left_eq box27970_7_gram36_right_eq box27970_7_gram37_checked box27970_7_gram38_checked

private def box27970_7_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_7_gram35_right.bind (run row27970Orientation.signs 32 0xb0a6ba74ba93a0536072a06276b170b1b781a781a281827121b0a3b9b2a671b461b4a184ba74a8748193a253a143607264b152b160b1a791b7819781327073b8a895a39571b461b470b495b391b361b385935273a14375b184b153b150b140b1b7815341b031a3b963b997b873b891b896b498b394b381b3ba43b04343b1))).map Grid.toRows)
private def box27970_7_gram39_run0 : Option (Grid 12) := box27970_7_gram39_run0Rows.map Grid.ofRows
private theorem box27970_7_gram39_run0_eq : (box27970_7_gram35_right.bind (run row27970Orientation.signs 32 0xb0a6ba74ba93a0536072a06276b170b1b781a781a281827121b0a3b9b2a671b461b4a184ba74a8748193a253a143607264b152b160b1a791b7819781327073b8a895a39571b461b470b495b391b361b385935273a14375b184b153b150b140b1b7815341b031a3b963b997b873b891b896b498b394b381b3ba43b04343b1)) = box27970_7_gram39_run0 := by decide +kernel

private def box27970_7_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_7_gram39_run0.bind (run row27970Orientation.signs 31 0xb0a6ba74ba93a0536072a06276b170b1b781a781a281827121b0a3b9b2a671b461b4a184ba74a8748193a253a143607264b152b160b1a791b78197813270))).map Grid.toRows)
private def box27970_7_gram39_run32 : Option (Grid 12) := box27970_7_gram39_run32Rows.map Grid.ofRows
private theorem box27970_7_gram39_run32_eq : (box27970_7_gram39_run0.bind (run row27970Orientation.signs 31 0xb0a6ba74ba93a0536072a06276b170b1b781a781a281827121b0a3b9b2a671b461b4a184ba74a8748193a253a143607264b152b160b1a791b78197813270)) = box27970_7_gram39_run32 := by decide +kernel

private theorem box27970_7_gram39_run : box27970_7_gram35_right.bind (run row27970Orientation.signs 63 0xb0a6ba74ba93a0536072a06276b170b1b781a781a281827121b0a3b9b2a671b461b4a184ba74a8748193a253a143607264b152b160b1a791b7819781327073b8a895a39571b461b470b495b391b361b385935273a14375b184b153b150b140b1b7815341b031a3b963b997b873b891b896b498b394b381b3ba43b04343b1) = box27970_7_gram39_run32 :=
  run_from_eq row27970Orientation.signs 32 31 0xb0a6ba74ba93a0536072a06276b170b1b781a781a281827121b0a3b9b2a671b461b4a184ba74a8748193a253a143607264b152b160b1a791b7819781327073b8a895a39571b461b470b495b391b361b385935273a14375b184b153b150b140b1b7815341b031a3b963b997b873b891b896b498b394b381b3ba43b04343b1 box27970_7_gram39_run0_eq (box27970_7_gram39_run32_eq)

def box27970_7_gram39 : Tree 12 := .close 63 0xb0a6ba74ba93a0536072a06276b170b1b781a781a281827121b0a3b9b2a671b461b4a184ba74a8748193a253a143607264b152b160b1a791b7819781327073b8a895a39571b461b470b495b391b361b385935273a14375b184b153b150b140b1b7815341b031a3b963b997b873b891b896b498b394b381b3ba43b04343b1
private theorem box27970_7_gram39_checked : box27970_7_gram39.checkToFrom row27970Orientation.signs (fun _ => false) box27970_7_gram35_right = true :=
  Tree.checkToFrom_close_eq box27970_7_gram39_run (by decide +kernel)

def box27970_7_gram35 : Tree 12 := .split 4 0xb08343b875b4b451 3 11 (-125544783990953) box27970_7_gram36 box27970_7_gram39
private theorem box27970_7_gram35_checked : box27970_7_gram35.checkToFrom row27970Orientation.signs (fun _ => false) box27970_7_gram34_left = true :=
  Tree.checkToFrom_split_eq box27970_7_gram35_run box27970_7_gram35_left_eq box27970_7_gram35_right_eq box27970_7_gram36_checked box27970_7_gram39_checked

private def box27970_7_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_7_gram34_right.bind (run row27970Orientation.signs 18 0x75b480b4b08385b1b7818271403143b885b463b471b480b484b143b1b781b451b051b031))).map Grid.toRows)
private def box27970_7_gram40_run0 : Option (Grid 12) := box27970_7_gram40_run0Rows.map Grid.ofRows
private theorem box27970_7_gram40_run0_eq : (box27970_7_gram34_right.bind (run row27970Orientation.signs 18 0x75b480b4b08385b1b7818271403143b885b463b471b480b484b143b1b781b451b051b031)) = box27970_7_gram40_run0 := by decide +kernel

private theorem box27970_7_gram40_run : box27970_7_gram34_right.bind (run row27970Orientation.signs 18 0x75b480b4b08385b1b7818271403143b885b463b471b480b484b143b1b781b451b051b031) = box27970_7_gram40_run0 :=
  box27970_7_gram40_run0_eq

private def box27970_7_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_7_gram40_run0 0 0 3 11 (-125544783990953) false).map Grid.toRows)
private def box27970_7_gram40_left : Option (Grid 12) := box27970_7_gram40_leftRows.map Grid.ofRows
private theorem box27970_7_gram40_left_eq : splitChild? row27970Orientation.signs box27970_7_gram40_run0 0 0 3 11 (-125544783990953) false = box27970_7_gram40_left := by decide +kernel

private def box27970_7_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_7_gram40_run0 0 0 3 11 (-125544783990953) true).map Grid.toRows)
private def box27970_7_gram40_right : Option (Grid 12) := box27970_7_gram40_rightRows.map Grid.ofRows
private theorem box27970_7_gram40_right_eq : splitChild? row27970Orientation.signs box27970_7_gram40_run0 0 0 3 11 (-125544783990953) true = box27970_7_gram40_right := by decide +kernel

private def box27970_7_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_7_gram40_left.bind (run row27970Orientation.signs 32 0x90a4a062a281827194a0213032a6a863a253a05360b2a062a891b2613250a3b960b952b661b4a194ba7465b364b361b3a25360b250b1a791978194b063b9a39597a4a194b274819396839183b08390835273a7535341403194b042b063b973b843b863b498b352b391b380b3b083908343b180b1b031))).map Grid.toRows)
private def box27970_7_gram41_run0 : Option (Grid 12) := box27970_7_gram41_run0Rows.map Grid.ofRows
private theorem box27970_7_gram41_run0_eq : (box27970_7_gram40_left.bind (run row27970Orientation.signs 32 0x90a4a062a281827194a0213032a6a863a253a05360b2a062a891b2613250a3b960b952b661b4a194ba7465b364b361b3a25360b250b1a791978194b063b9a39597a4a194b274819396839183b08390835273a7535341403194b042b063b973b843b863b498b352b391b380b3b083908343b180b1b031)) = box27970_7_gram41_run0 := by decide +kernel

private def box27970_7_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_7_gram41_run0.bind (run row27970Orientation.signs 27 0x90a4a062a281827194a0213032a6a863a253a05360b2a062a891b2613250a3b960b952b661b4a194ba7465b364b361b3a25360b250b1))).map Grid.toRows)
private def box27970_7_gram41_run32 : Option (Grid 12) := box27970_7_gram41_run32Rows.map Grid.ofRows
private theorem box27970_7_gram41_run32_eq : (box27970_7_gram41_run0.bind (run row27970Orientation.signs 27 0x90a4a062a281827194a0213032a6a863a253a05360b2a062a891b2613250a3b960b952b661b4a194ba7465b364b361b3a25360b250b1)) = box27970_7_gram41_run32 := by decide +kernel

private theorem box27970_7_gram41_run : box27970_7_gram40_left.bind (run row27970Orientation.signs 59 0x90a4a062a281827194a0213032a6a863a253a05360b2a062a891b2613250a3b960b952b661b4a194ba7465b364b361b3a25360b250b1a791978194b063b9a39597a4a194b274819396839183b08390835273a7535341403194b042b063b973b843b863b498b352b391b380b3b083908343b180b1b031) = box27970_7_gram41_run32 :=
  run_from_eq row27970Orientation.signs 32 27 0x90a4a062a281827194a0213032a6a863a253a05360b2a062a891b2613250a3b960b952b661b4a194ba7465b364b361b3a25360b250b1a791978194b063b9a39597a4a194b274819396839183b08390835273a7535341403194b042b063b973b843b863b498b352b391b380b3b083908343b180b1b031 box27970_7_gram41_run0_eq (box27970_7_gram41_run32_eq)

def box27970_7_gram41 : Tree 12 := .close 59 0x90a4a062a281827194a0213032a6a863a253a05360b2a062a891b2613250a3b960b952b661b4a194ba7465b364b361b3a25360b250b1a791978194b063b9a39597a4a194b274819396839183b08390835273a7535341403194b042b063b973b843b863b498b352b391b380b3b083908343b180b1b031
private theorem box27970_7_gram41_checked : box27970_7_gram41.checkToFrom row27970Orientation.signs (fun _ => false) box27970_7_gram40_left = true :=
  Tree.checkToFrom_close_eq box27970_7_gram41_run (by decide +kernel)

private def box27970_7_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_7_gram40_right.bind (run row27970Orientation.signs 12 0x52b665b3b083a86363b9a89585939683534163b998b391b3))).map Grid.toRows)
private def box27970_7_gram42_run0 : Option (Grid 12) := box27970_7_gram42_run0Rows.map Grid.ofRows
private theorem box27970_7_gram42_run0_eq : (box27970_7_gram40_right.bind (run row27970Orientation.signs 12 0x52b665b3b083a86363b9a89585939683534163b998b391b3)) = box27970_7_gram42_run0 := by decide +kernel

private theorem box27970_7_gram42_run : box27970_7_gram40_right.bind (run row27970Orientation.signs 12 0x52b665b3b083a86363b9a89585939683534163b998b391b3) = box27970_7_gram42_run0 :=
  box27970_7_gram42_run0_eq

private def box27970_7_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_7_gram42_run0 0 0 1 11 (73894767788959) false).map Grid.toRows)
private def box27970_7_gram42_left : Option (Grid 12) := box27970_7_gram42_leftRows.map Grid.ofRows
private theorem box27970_7_gram42_left_eq : splitChild? row27970Orientation.signs box27970_7_gram42_run0 0 0 1 11 (73894767788959) false = box27970_7_gram42_left := by decide +kernel

private def box27970_7_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_7_gram42_run0 0 0 1 11 (73894767788959) true).map Grid.toRows)
private def box27970_7_gram42_right : Option (Grid 12) := box27970_7_gram42_rightRows.map Grid.ofRows
private theorem box27970_7_gram42_right_eq : splitChild? row27970Orientation.signs box27970_7_gram42_run0 0 0 1 11 (73894767788959) true = box27970_7_gram42_right := by decide +kernel

private def box27970_7_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_7_gram42_left.bind (run row27970Orientation.signs 32 0xb2a0ba90b24042b7b2a6ba74ba939083a253a053a06252b1a791b7819781a281827152b042b021b03270a8b9a3b960b973b8b2a6a89571b480b470b4a194ba7495b391b3a253607285b170b1a791b7819781534194b091b03270a3b997b873b8528775b471b470b4a184ba5481b39083a14384b143b180b170b150b140b1b781b451b031))).map Grid.toRows)
private def box27970_7_gram43_run0 : Option (Grid 12) := box27970_7_gram43_run0Rows.map Grid.ofRows
private theorem box27970_7_gram43_run0_eq : (box27970_7_gram42_left.bind (run row27970Orientation.signs 32 0xb2a0ba90b24042b7b2a6ba74ba939083a253a053a06252b1a791b7819781a281827152b042b021b03270a8b9a3b960b973b8b2a6a89571b480b470b4a194ba7495b391b3a253607285b170b1a791b7819781534194b091b03270a3b997b873b8528775b471b470b4a184ba5481b39083a14384b143b180b170b150b140b1b781b451b031)) = box27970_7_gram43_run0 := by decide +kernel

private def box27970_7_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_7_gram43_run0.bind (run row27970Orientation.signs 32 0xb2a0ba90b24042b7b2a6ba74ba939083a253a053a06252b1a791b7819781a281827152b042b021b03270a8b9a3b960b973b8b2a6a89571b480b470b4a194ba7495b391b3))).map Grid.toRows)
private def box27970_7_gram43_run32 : Option (Grid 12) := box27970_7_gram43_run32Rows.map Grid.ofRows
private theorem box27970_7_gram43_run32_eq : (box27970_7_gram43_run0.bind (run row27970Orientation.signs 32 0xb2a0ba90b24042b7b2a6ba74ba939083a253a053a06252b1a791b7819781a281827152b042b021b03270a8b9a3b960b973b8b2a6a89571b480b470b4a194ba7495b391b3)) = box27970_7_gram43_run32 := by decide +kernel

private def box27970_7_gram43_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_7_gram43_run32.bind (run row27970Orientation.signs 2 0xb2a0ba90))).map Grid.toRows)
private def box27970_7_gram43_run64 : Option (Grid 12) := box27970_7_gram43_run64Rows.map Grid.ofRows
private theorem box27970_7_gram43_run64_eq : (box27970_7_gram43_run32.bind (run row27970Orientation.signs 2 0xb2a0ba90)) = box27970_7_gram43_run64 := by decide +kernel

private theorem box27970_7_gram43_run : box27970_7_gram42_left.bind (run row27970Orientation.signs 66 0xb2a0ba90b24042b7b2a6ba74ba939083a253a053a06252b1a791b7819781a281827152b042b021b03270a8b9a3b960b973b8b2a6a89571b480b470b4a194ba7495b391b3a253607285b170b1a791b7819781534194b091b03270a3b997b873b8528775b471b470b4a184ba5481b39083a14384b143b180b170b150b140b1b781b451b031) = box27970_7_gram43_run64 :=
  run_from_eq row27970Orientation.signs 32 34 0xb2a0ba90b24042b7b2a6ba74ba939083a253a053a06252b1a791b7819781a281827152b042b021b03270a8b9a3b960b973b8b2a6a89571b480b470b4a194ba7495b391b3a253607285b170b1a791b7819781534194b091b03270a3b997b873b8528775b471b470b4a184ba5481b39083a14384b143b180b170b150b140b1b781b451b031 box27970_7_gram43_run0_eq (run_from_eq row27970Orientation.signs 32 2 0xb2a0ba90b24042b7b2a6ba74ba939083a253a053a06252b1a791b7819781a281827152b042b021b03270a8b9a3b960b973b8b2a6a89571b480b470b4a194ba7495b391b3 box27970_7_gram43_run32_eq (box27970_7_gram43_run64_eq))

def box27970_7_gram43 : Tree 12 := .close 66 0xb2a0ba90b24042b7b2a6ba74ba939083a253a053a06252b1a791b7819781a281827152b042b021b03270a8b9a3b960b973b8b2a6a89571b480b470b4a194ba7495b391b3a253607285b170b1a791b7819781534194b091b03270a3b997b873b8528775b471b470b4a184ba5481b39083a14384b143b180b170b150b140b1b781b451b031
private theorem box27970_7_gram43_checked : box27970_7_gram43.checkToFrom row27970Orientation.signs (fun _ => false) box27970_7_gram42_left = true :=
  Tree.checkToFrom_close_eq box27970_7_gram43_run (by decide +kernel)

private def box27970_7_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_7_gram42_right.bind (run row27970Orientation.signs 32 0x90a4a062a2b194b094a0ba90219060a9b2a692a6a1849083a863a253925360b2a06252b192818271219063b960b9b2a692a6a89592b471b480b4a1939683b08390835273a253a05360b25341403194b0a3b973b843b8528775b463b480b4b274ba5491b3908385b184b143b180b150b1b781b451b031))).map Grid.toRows)
private def box27970_7_gram44_run0 : Option (Grid 12) := box27970_7_gram44_run0Rows.map Grid.ofRows
private theorem box27970_7_gram44_run0_eq : (box27970_7_gram42_right.bind (run row27970Orientation.signs 32 0x90a4a062a2b194b094a0ba90219060a9b2a692a6a1849083a863a253925360b2a06252b192818271219063b960b9b2a692a6a89592b471b480b4a1939683b08390835273a253a05360b25341403194b0a3b973b843b8528775b463b480b4b274ba5491b3908385b184b143b180b150b1b781b451b031)) = box27970_7_gram44_run0 := by decide +kernel

private def box27970_7_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_7_gram44_run0.bind (run row27970Orientation.signs 27 0x90a4a062a2b194b094a0ba90219060a9b2a692a6a1849083a863a253925360b2a06252b192818271219063b960b9b2a692a6a89592b4))).map Grid.toRows)
private def box27970_7_gram44_run32 : Option (Grid 12) := box27970_7_gram44_run32Rows.map Grid.ofRows
private theorem box27970_7_gram44_run32_eq : (box27970_7_gram44_run0.bind (run row27970Orientation.signs 27 0x90a4a062a2b194b094a0ba90219060a9b2a692a6a1849083a863a253925360b2a06252b192818271219063b960b9b2a692a6a89592b4)) = box27970_7_gram44_run32 := by decide +kernel

private theorem box27970_7_gram44_run : box27970_7_gram42_right.bind (run row27970Orientation.signs 59 0x90a4a062a2b194b094a0ba90219060a9b2a692a6a1849083a863a253925360b2a06252b192818271219063b960b9b2a692a6a89592b471b480b4a1939683b08390835273a253a05360b25341403194b0a3b973b843b8528775b463b480b4b274ba5491b3908385b184b143b180b150b1b781b451b031) = box27970_7_gram44_run32 :=
  run_from_eq row27970Orientation.signs 32 27 0x90a4a062a2b194b094a0ba90219060a9b2a692a6a1849083a863a253925360b2a06252b192818271219063b960b9b2a692a6a89592b471b480b4a1939683b08390835273a253a05360b25341403194b0a3b973b843b8528775b463b480b4b274ba5491b3908385b184b143b180b150b1b781b451b031 box27970_7_gram44_run0_eq (box27970_7_gram44_run32_eq)

def box27970_7_gram44 : Tree 12 := .close 59 0x90a4a062a2b194b094a0ba90219060a9b2a692a6a1849083a863a253925360b2a06252b192818271219063b960b9b2a692a6a89592b471b480b4a1939683b08390835273a253a05360b25341403194b0a3b973b843b8528775b463b480b4b274ba5491b3908385b184b143b180b150b1b781b451b031
private theorem box27970_7_gram44_checked : box27970_7_gram44.checkToFrom row27970Orientation.signs (fun _ => false) box27970_7_gram42_right = true :=
  Tree.checkToFrom_close_eq box27970_7_gram44_run (by decide +kernel)

def box27970_7_gram42 : Tree 12 := .split 12 0x52b665b3b083a86363b9a89585939683534163b998b391b3 1 11 (73894767788959) box27970_7_gram43 box27970_7_gram44
private theorem box27970_7_gram42_checked : box27970_7_gram42.checkToFrom row27970Orientation.signs (fun _ => false) box27970_7_gram40_right = true :=
  Tree.checkToFrom_split_eq box27970_7_gram42_run box27970_7_gram42_left_eq box27970_7_gram42_right_eq box27970_7_gram43_checked box27970_7_gram44_checked

def box27970_7_gram40 : Tree 12 := .split 18 0x75b480b4b08385b1b7818271403143b885b463b471b480b484b143b1b781b451b051b031 3 11 (-125544783990953) box27970_7_gram41 box27970_7_gram42
private theorem box27970_7_gram40_checked : box27970_7_gram40.checkToFrom row27970Orientation.signs (fun _ => false) box27970_7_gram34_right = true :=
  Tree.checkToFrom_split_eq box27970_7_gram40_run box27970_7_gram40_left_eq box27970_7_gram40_right_eq box27970_7_gram41_checked box27970_7_gram42_checked

def box27970_7_gram34 : Tree 12 := .split 2 0xa89398b3 1 11 (66359315458076) box27970_7_gram35 box27970_7_gram40
private theorem box27970_7_gram34_checked : box27970_7_gram34.checkToFrom row27970Orientation.signs (fun _ => false) box27970_7_gram28_right = true :=
  Tree.checkToFrom_split_eq box27970_7_gram34_run box27970_7_gram34_left_eq box27970_7_gram34_right_eq box27970_7_gram35_checked box27970_7_gram40_checked

def box27970_7_gram28 : Tree 12 := .split 2 0xb781b451 3 11 (-137144582048528) box27970_7_gram29 box27970_7_gram34
theorem box27970_7_gram28_checked : box27970_7_gram28.checkToFrom row27970Orientation.signs (fun _ => false) box27970_7_gram12_right = true :=
  Tree.checkToFrom_split_eq box27970_7_gram28_run box27970_7_gram28_left_eq box27970_7_gram28_right_eq box27970_7_gram29_checked box27970_7_gram34_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
