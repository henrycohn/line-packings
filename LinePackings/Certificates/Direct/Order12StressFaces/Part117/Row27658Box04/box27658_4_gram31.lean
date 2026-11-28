module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box04.Bounds

/-! # Gram checks for row 27658 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27658_4_gram31_run : box27658_4_gram30_left.bind (run row27658Orientation.signs 0 0x0) = box27658_4_gram30_left :=
  run_from_zero row27658Orientation.signs 0 box27658_4_gram30_left

private def box27658_4_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram30_left 0 0 1 7 (-115490134553971) false).map Grid.toRows)
private def box27658_4_gram31_left : Option (Grid 12) := box27658_4_gram31_leftRows.map Grid.ofRows
private theorem box27658_4_gram31_left_eq : splitChild? row27658Orientation.signs box27658_4_gram30_left 0 0 1 7 (-115490134553971) false = box27658_4_gram31_left := by decide +kernel

private def box27658_4_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram30_left 0 0 1 7 (-115490134553971) true).map Grid.toRows)
private def box27658_4_gram31_right : Option (Grid 12) := box27658_4_gram31_rightRows.map Grid.ofRows
private theorem box27658_4_gram31_right_eq : splitChild? row27658Orientation.signs box27658_4_gram30_left 0 0 1 7 (-115490134553971) true = box27658_4_gram31_right := by decide +kernel

private def box27658_4_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram31_left.bind (run row27658Orientation.signs 7 0xa175b38454714371807143707310))).map Grid.toRows)
private def box27658_4_gram32_run0 : Option (Grid 12) := box27658_4_gram32_run0Rows.map Grid.ofRows
private theorem box27658_4_gram32_run0_eq : (box27658_4_gram31_left.bind (run row27658Orientation.signs 7 0xa175b38454714371807143707310)) = box27658_4_gram32_run0 := by decide +kernel

private theorem box27658_4_gram32_run : box27658_4_gram31_left.bind (run row27658Orientation.signs 7 0xa175b38454714371807143707310) = box27658_4_gram32_run0 :=
  box27658_4_gram32_run0_eq

private def box27658_4_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram32_run0 0 0 0 7 (76570603285805) false).map Grid.toRows)
private def box27658_4_gram32_left : Option (Grid 12) := box27658_4_gram32_leftRows.map Grid.ofRows
private theorem box27658_4_gram32_left_eq : splitChild? row27658Orientation.signs box27658_4_gram32_run0 0 0 0 7 (76570603285805) false = box27658_4_gram32_left := by decide +kernel

private def box27658_4_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram32_run0 0 0 0 7 (76570603285805) true).map Grid.toRows)
private def box27658_4_gram32_right : Option (Grid 12) := box27658_4_gram32_rightRows.map Grid.ofRows
private theorem box27658_4_gram32_right_eq : splitChild? row27658Orientation.signs box27658_4_gram32_run0 0 0 0 7 (76570603285805) true = box27658_4_gram32_right := by decide +kernel

private def box27658_4_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram32_left.bind (run row27658Orientation.signs 16 0x9740907350735341403143709740403143702130b08391734031437032707310))).map Grid.toRows)
private def box27658_4_gram33_run0 : Option (Grid 12) := box27658_4_gram33_run0Rows.map Grid.ofRows
private theorem box27658_4_gram33_run0_eq : (box27658_4_gram32_left.bind (run row27658Orientation.signs 16 0x9740907350735341403143709740403143702130b08391734031437032707310)) = box27658_4_gram33_run0 := by decide +kernel

private theorem box27658_4_gram33_run : box27658_4_gram32_left.bind (run row27658Orientation.signs 16 0x9740907350735341403143709740403143702130b08391734031437032707310) = box27658_4_gram33_run0 :=
  box27658_4_gram33_run0_eq

private def box27658_4_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram33_run0 0 0 1 7 (-121389146790332) false).map Grid.toRows)
private def box27658_4_gram33_left : Option (Grid 12) := box27658_4_gram33_leftRows.map Grid.ofRows
private theorem box27658_4_gram33_left_eq : splitChild? row27658Orientation.signs box27658_4_gram33_run0 0 0 1 7 (-121389146790332) false = box27658_4_gram33_left := by decide +kernel

private def box27658_4_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram33_run0 0 0 1 7 (-121389146790332) true).map Grid.toRows)
private def box27658_4_gram33_right : Option (Grid 12) := box27658_4_gram33_rightRows.map Grid.ofRows
private theorem box27658_4_gram33_right_eq : splitChild? row27658Orientation.signs box27658_4_gram33_run0 0 0 1 7 (-121389146790332) true = box27658_4_gram33_right := by decide +kernel

private def box27658_4_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram33_left.bind (run row27658Orientation.signs 32 0x63977632639776326397763263977632b29092709740954065ba90739740b540b084907350714051504140319740b3848073547143718271807150714031437032707310))).map Grid.toRows)
private def box27658_4_gram34_run0 : Option (Grid 12) := box27658_4_gram34_run0Rows.map Grid.ofRows
private theorem box27658_4_gram34_run0_eq : (box27658_4_gram33_left.bind (run row27658Orientation.signs 32 0x63977632639776326397763263977632b29092709740954065ba90739740b540b084907350714051504140319740b3848073547143718271807150714031437032707310)) = box27658_4_gram34_run0 := by decide +kernel

private def box27658_4_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram34_run0.bind (run row27658Orientation.signs 2 0x63977632))).map Grid.toRows)
private def box27658_4_gram34_run32 : Option (Grid 12) := box27658_4_gram34_run32Rows.map Grid.ofRows
private theorem box27658_4_gram34_run32_eq : (box27658_4_gram34_run0.bind (run row27658Orientation.signs 2 0x63977632)) = box27658_4_gram34_run32 := by decide +kernel

private theorem box27658_4_gram34_run : box27658_4_gram33_left.bind (run row27658Orientation.signs 34 0x63977632639776326397763263977632b29092709740954065ba90739740b540b084907350714051504140319740b3848073547143718271807150714031437032707310) = box27658_4_gram34_run32 :=
  run_from_eq row27658Orientation.signs 32 2 0x63977632639776326397763263977632b29092709740954065ba90739740b540b084907350714051504140319740b3848073547143718271807150714031437032707310 box27658_4_gram34_run0_eq (box27658_4_gram34_run32_eq)

private def box27658_4_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram34_run32 0 0 0 7 (70704036950015) false).map Grid.toRows)
private def box27658_4_gram34_left : Option (Grid 12) := box27658_4_gram34_leftRows.map Grid.ofRows
private theorem box27658_4_gram34_left_eq : splitChild? row27658Orientation.signs box27658_4_gram34_run32 0 0 0 7 (70704036950015) false = box27658_4_gram34_left := by decide +kernel

private def box27658_4_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram34_run32 0 0 0 7 (70704036950015) true).map Grid.toRows)
private def box27658_4_gram34_right : Option (Grid 12) := box27658_4_gram34_rightRows.map Grid.ofRows
private theorem box27658_4_gram34_right_eq : splitChild? row27658Orientation.signs box27658_4_gram34_run32 0 0 0 7 (70704036950015) true = box27658_4_gram34_right := by decide +kernel

private def box27658_4_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram34_left.bind (run row27658Orientation.signs 32 0x926565a3a3526532927097409540a3b96397a2969073b352b281a351405153419270a95097409540b296b6a59073b152a052653243715271507153414031437092703270217097407310))).map Grid.toRows)
private def box27658_4_gram35_run0 : Option (Grid 12) := box27658_4_gram35_run0Rows.map Grid.ofRows
private theorem box27658_4_gram35_run0_eq : (box27658_4_gram34_left.bind (run row27658Orientation.signs 32 0x926565a3a3526532927097409540a3b96397a2969073b352b281a351405153419270a95097409540b296b6a59073b152a052653243715271507153414031437092703270217097407310)) = box27658_4_gram35_run0 := by decide +kernel

private def box27658_4_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram35_run0.bind (run row27658Orientation.signs 5 0x926565a3a35265329270))).map Grid.toRows)
private def box27658_4_gram35_run32 : Option (Grid 12) := box27658_4_gram35_run32Rows.map Grid.ofRows
private theorem box27658_4_gram35_run32_eq : (box27658_4_gram35_run0.bind (run row27658Orientation.signs 5 0x926565a3a35265329270)) = box27658_4_gram35_run32 := by decide +kernel

private theorem box27658_4_gram35_run : box27658_4_gram34_left.bind (run row27658Orientation.signs 37 0x926565a3a3526532927097409540a3b96397a2969073b352b281a351405153419270a95097409540b296b6a59073b152a052653243715271507153414031437092703270217097407310) = box27658_4_gram35_run32 :=
  run_from_eq row27658Orientation.signs 32 5 0x926565a3a3526532927097409540a3b96397a2969073b352b281a351405153419270a95097409540b296b6a59073b152a052653243715271507153414031437092703270217097407310 box27658_4_gram35_run0_eq (box27658_4_gram35_run32_eq)

def box27658_4_gram35 : Tree 12 := .close 37 0x926565a3a3526532927097409540a3b96397a2969073b352b281a351405153419270a95097409540b296b6a59073b152a052653243715271507153414031437092703270217097407310
private theorem box27658_4_gram35_checked : box27658_4_gram35.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram34_left = true :=
  Tree.checkToFrom_close_eq box27658_4_gram35_run (by decide +kernel)

private def box27658_4_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram34_right.bind (run row27658Orientation.signs 30 0x716565a36573a35276326132a2615341a32121702130a3b96397a9b6b6a5a265a165b384b59365735273617376324371a35153414370327097407310))).map Grid.toRows)
private def box27658_4_gram36_run0 : Option (Grid 12) := box27658_4_gram36_run0Rows.map Grid.ofRows
private theorem box27658_4_gram36_run0_eq : (box27658_4_gram34_right.bind (run row27658Orientation.signs 30 0x716565a36573a35276326132a2615341a32121702130a3b96397a9b6b6a5a265a165b384b59365735273617376324371a35153414370327097407310)) = box27658_4_gram36_run0 := by decide +kernel

private theorem box27658_4_gram36_run : box27658_4_gram34_right.bind (run row27658Orientation.signs 30 0x716565a36573a35276326132a2615341a32121702130a3b96397a9b6b6a5a265a165b384b59365735273617376324371a35153414370327097407310) = box27658_4_gram36_run0 :=
  box27658_4_gram36_run0_eq

def box27658_4_gram36 : Tree 12 := .close 30 0x716565a36573a35276326132a2615341a32121702130a3b96397a9b6b6a5a265a165b384b59365735273617376324371a35153414370327097407310
private theorem box27658_4_gram36_checked : box27658_4_gram36.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram34_right = true :=
  Tree.checkToFrom_close_eq box27658_4_gram36_run (by decide +kernel)

def box27658_4_gram34 : Tree 12 := .split 34 0x63977632639776326397763263977632b29092709740954065ba90739740b540b084907350714051504140319740b3848073547143718271807150714031437032707310 0 7 (70704036950015) box27658_4_gram35 box27658_4_gram36
private theorem box27658_4_gram34_checked : box27658_4_gram34.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram33_left = true :=
  Tree.checkToFrom_split_eq box27658_4_gram34_run box27658_4_gram34_left_eq box27658_4_gram34_right_eq box27658_4_gram35_checked box27658_4_gram36_checked

private def box27658_4_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram33_right.bind (run row27658Orientation.signs 32 0x21b8b2a5b593b1a2b352b152a152b281a296b2a5a952b152a950a296b2a5b593a0529270a9509540a2969073a0529270a95097409540a296a052a950a2969073a0529270a95097409540a29690739270a9509740954090735341b2909740b184b084b1939073915240519270917097409540b38490738073a0525471437182715271507140714051502121707310))).map Grid.toRows)
private def box27658_4_gram37_run0 : Option (Grid 12) := box27658_4_gram37_run0Rows.map Grid.ofRows
private theorem box27658_4_gram37_run0_eq : (box27658_4_gram33_right.bind (run row27658Orientation.signs 32 0x21b8b2a5b593b1a2b352b152a152b281a296b2a5a952b152a950a296b2a5b593a0529270a9509540a2969073a0529270a95097409540a296a052a950a2969073a0529270a95097409540a29690739270a9509740954090735341b2909740b184b084b1939073915240519270917097409540b38490738073a0525471437182715271507140714051502121707310)) = box27658_4_gram37_run0 := by decide +kernel

private def box27658_4_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram37_run0.bind (run row27658Orientation.signs 32 0x21b8b2a5b593b1a2b352b152a152b281a296b2a5a952b152a950a296b2a5b593a0529270a9509540a2969073a0529270a95097409540a296a052a950a2969073a0529270a95097409540a2969073))).map Grid.toRows)
private def box27658_4_gram37_run32 : Option (Grid 12) := box27658_4_gram37_run32Rows.map Grid.ofRows
private theorem box27658_4_gram37_run32_eq : (box27658_4_gram37_run0.bind (run row27658Orientation.signs 32 0x21b8b2a5b593b1a2b352b152a152b281a296b2a5a952b152a950a296b2a5b593a0529270a9509540a2969073a0529270a95097409540a296a052a950a2969073a0529270a95097409540a2969073)) = box27658_4_gram37_run32 := by decide +kernel

private def box27658_4_gram37_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram37_run32.bind (run row27658Orientation.signs 7 0x21b8b2a5b593b1a2b352b152a152))).map Grid.toRows)
private def box27658_4_gram37_run64 : Option (Grid 12) := box27658_4_gram37_run64Rows.map Grid.ofRows
private theorem box27658_4_gram37_run64_eq : (box27658_4_gram37_run32.bind (run row27658Orientation.signs 7 0x21b8b2a5b593b1a2b352b152a152)) = box27658_4_gram37_run64 := by decide +kernel

private theorem box27658_4_gram37_run : box27658_4_gram33_right.bind (run row27658Orientation.signs 71 0x21b8b2a5b593b1a2b352b152a152b281a296b2a5a952b152a950a296b2a5b593a0529270a9509540a2969073a0529270a95097409540a296a052a950a2969073a0529270a95097409540a29690739270a9509740954090735341b2909740b184b084b1939073915240519270917097409540b38490738073a0525471437182715271507140714051502121707310) = box27658_4_gram37_run64 :=
  run_from_eq row27658Orientation.signs 32 39 0x21b8b2a5b593b1a2b352b152a152b281a296b2a5a952b152a950a296b2a5b593a0529270a9509540a2969073a0529270a95097409540a296a052a950a2969073a0529270a95097409540a29690739270a9509740954090735341b2909740b184b084b1939073915240519270917097409540b38490738073a0525471437182715271507140714051502121707310 box27658_4_gram37_run0_eq (run_from_eq row27658Orientation.signs 32 7 0x21b8b2a5b593b1a2b352b152a152b281a296b2a5a952b152a950a296b2a5b593a0529270a9509540a2969073a0529270a95097409540a296a052a950a2969073a0529270a95097409540a2969073 box27658_4_gram37_run32_eq (box27658_4_gram37_run64_eq))

def box27658_4_gram37 : Tree 12 := .close 71 0x21b8b2a5b593b1a2b352b152a152b281a296b2a5a952b152a950a296b2a5b593a0529270a9509540a2969073a0529270a95097409540a296a052a950a2969073a0529270a95097409540a29690739270a9509740954090735341b2909740b184b084b1939073915240519270917097409540b38490738073a0525471437182715271507140714051502121707310
private theorem box27658_4_gram37_checked : box27658_4_gram37.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram33_right = true :=
  Tree.checkToFrom_close_eq box27658_4_gram37_run (by decide +kernel)

def box27658_4_gram33 : Tree 12 := .split 16 0x9740907350735341403143709740403143702130b08391734031437032707310 1 7 (-121389146790332) box27658_4_gram34 box27658_4_gram37
private theorem box27658_4_gram33_checked : box27658_4_gram33.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram32_left = true :=
  Tree.checkToFrom_split_eq box27658_4_gram33_run box27658_4_gram33_left_eq box27658_4_gram33_right_eq box27658_4_gram34_checked box27658_4_gram37_checked

private def box27658_4_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram32_right.bind (run row27658Orientation.signs 21 0x65ba90739740b540b084907350734051534140319740b083807376324371807150714031437032707310))).map Grid.toRows)
private def box27658_4_gram38_run0 : Option (Grid 12) := box27658_4_gram38_run0Rows.map Grid.ofRows
private theorem box27658_4_gram38_run0_eq : (box27658_4_gram32_right.bind (run row27658Orientation.signs 21 0x65ba90739740b540b084907350734051534140319740b083807376324371807150714031437032707310)) = box27658_4_gram38_run0 := by decide +kernel

private theorem box27658_4_gram38_run : box27658_4_gram32_right.bind (run row27658Orientation.signs 21 0x65ba90739740b540b084907350734051534140319740b083807376324371807150714031437032707310) = box27658_4_gram38_run0 :=
  box27658_4_gram38_run0_eq

private def box27658_4_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram38_run0 0 0 1 7 (-121389146790332) false).map Grid.toRows)
private def box27658_4_gram38_left : Option (Grid 12) := box27658_4_gram38_leftRows.map Grid.ofRows
private theorem box27658_4_gram38_left_eq : splitChild? row27658Orientation.signs box27658_4_gram38_run0 0 0 1 7 (-121389146790332) false = box27658_4_gram38_left := by decide +kernel

private def box27658_4_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram38_run0 0 0 1 7 (-121389146790332) true).map Grid.toRows)
private def box27658_4_gram38_right : Option (Grid 12) := box27658_4_gram38_rightRows.map Grid.ofRows
private theorem box27658_4_gram38_right_eq : splitChild? row27658Orientation.signs box27658_4_gram38_run0 0 0 1 7 (-121389146790332) true = box27658_4_gram38_right := by decide +kernel

private def box27658_4_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram38_left.bind (run row27658Orientation.signs 27 0x716565a3a35276326132a2615341a321a3b96397a9b6b6a5a265a165b3846573527361732173763254714371a3515341437032707310))).map Grid.toRows)
private def box27658_4_gram39_run0 : Option (Grid 12) := box27658_4_gram39_run0Rows.map Grid.ofRows
private theorem box27658_4_gram39_run0_eq : (box27658_4_gram38_left.bind (run row27658Orientation.signs 27 0x716565a3a35276326132a2615341a321a3b96397a9b6b6a5a265a165b3846573527361732173763254714371a3515341437032707310)) = box27658_4_gram39_run0 := by decide +kernel

private theorem box27658_4_gram39_run : box27658_4_gram38_left.bind (run row27658Orientation.signs 27 0x716565a3a35276326132a2615341a321a3b96397a9b6b6a5a265a165b3846573527361732173763254714371a3515341437032707310) = box27658_4_gram39_run0 :=
  box27658_4_gram39_run0_eq

def box27658_4_gram39 : Tree 12 := .close 27 0x716565a3a35276326132a2615341a321a3b96397a9b6b6a5a265a165b3846573527361732173763254714371a3515341437032707310
private theorem box27658_4_gram39_checked : box27658_4_gram39.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram38_left = true :=
  Tree.checkToFrom_close_eq box27658_4_gram39_run (by decide +kernel)

private def box27658_4_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram38_right.bind (run row27658Orientation.signs 24 0x52a6a2536532a3b96397a9b6b6a5b5936532a3519740954065bab593527340515341504140319540b384547143715071))).map Grid.toRows)
private def box27658_4_gram40_run0 : Option (Grid 12) := box27658_4_gram40_run0Rows.map Grid.ofRows
private theorem box27658_4_gram40_run0_eq : (box27658_4_gram38_right.bind (run row27658Orientation.signs 24 0x52a6a2536532a3b96397a9b6b6a5b5936532a3519740954065bab593527340515341504140319540b384547143715071)) = box27658_4_gram40_run0 := by decide +kernel

private theorem box27658_4_gram40_run : box27658_4_gram38_right.bind (run row27658Orientation.signs 24 0x52a6a2536532a3b96397a9b6b6a5b5936532a3519740954065bab593527340515341504140319540b384547143715071) = box27658_4_gram40_run0 :=
  box27658_4_gram40_run0_eq

def box27658_4_gram40 : Tree 12 := .close 24 0x52a6a2536532a3b96397a9b6b6a5b5936532a3519740954065bab593527340515341504140319540b384547143715071
private theorem box27658_4_gram40_checked : box27658_4_gram40.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram38_right = true :=
  Tree.checkToFrom_close_eq box27658_4_gram40_run (by decide +kernel)

def box27658_4_gram38 : Tree 12 := .split 21 0x65ba90739740b540b084907350734051534140319740b083807376324371807150714031437032707310 1 7 (-121389146790332) box27658_4_gram39 box27658_4_gram40
private theorem box27658_4_gram38_checked : box27658_4_gram38.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram32_right = true :=
  Tree.checkToFrom_split_eq box27658_4_gram38_run box27658_4_gram38_left_eq box27658_4_gram38_right_eq box27658_4_gram39_checked box27658_4_gram40_checked

def box27658_4_gram32 : Tree 12 := .split 7 0xa175b38454714371807143707310 0 7 (76570603285805) box27658_4_gram33 box27658_4_gram38
private theorem box27658_4_gram32_checked : box27658_4_gram32.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram31_left = true :=
  Tree.checkToFrom_split_eq box27658_4_gram32_run box27658_4_gram32_left_eq box27658_4_gram32_right_eq box27658_4_gram33_checked box27658_4_gram38_checked

private def box27658_4_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram31_right.bind (run row27658Orientation.signs 3 0xb38485415471))).map Grid.toRows)
private def box27658_4_gram41_run0 : Option (Grid 12) := box27658_4_gram41_run0Rows.map Grid.ofRows
private theorem box27658_4_gram41_run0_eq : (box27658_4_gram31_right.bind (run row27658Orientation.signs 3 0xb38485415471)) = box27658_4_gram41_run0 := by decide +kernel

private theorem box27658_4_gram41_run : box27658_4_gram31_right.bind (run row27658Orientation.signs 3 0xb38485415471) = box27658_4_gram41_run0 :=
  box27658_4_gram41_run0_eq

private def box27658_4_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram41_run0 0 0 0 7 (76570603285805) false).map Grid.toRows)
private def box27658_4_gram41_left : Option (Grid 12) := box27658_4_gram41_leftRows.map Grid.ofRows
private theorem box27658_4_gram41_left_eq : splitChild? row27658Orientation.signs box27658_4_gram41_run0 0 0 0 7 (76570603285805) false = box27658_4_gram41_left := by decide +kernel

private def box27658_4_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram41_run0 0 0 0 7 (76570603285805) true).map Grid.toRows)
private def box27658_4_gram41_right : Option (Grid 12) := box27658_4_gram41_rightRows.map Grid.ofRows
private theorem box27658_4_gram41_right_eq : splitChild? row27658Orientation.signs box27658_4_gram41_run0 0 0 0 7 (76570603285805) true = box27658_4_gram41_right := by decide +kernel

private def box27658_4_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram41_left.bind (run row27658Orientation.signs 20 0x917497404051321052715071b2909270b17021709740b5402130b0845074b0838073407132707310))).map Grid.toRows)
private def box27658_4_gram42_run0 : Option (Grid 12) := box27658_4_gram42_run0Rows.map Grid.ofRows
private theorem box27658_4_gram42_run0_eq : (box27658_4_gram41_left.bind (run row27658Orientation.signs 20 0x917497404051321052715071b2909270b17021709740b5402130b0845074b0838073407132707310)) = box27658_4_gram42_run0 := by decide +kernel

private theorem box27658_4_gram42_run : box27658_4_gram41_left.bind (run row27658Orientation.signs 20 0x917497404051321052715071b2909270b17021709740b5402130b0845074b0838073407132707310) = box27658_4_gram42_run0 :=
  box27658_4_gram42_run0_eq

private def box27658_4_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram42_run0 0 0 1 7 (-109591122317611) false).map Grid.toRows)
private def box27658_4_gram42_left : Option (Grid 12) := box27658_4_gram42_leftRows.map Grid.ofRows
private theorem box27658_4_gram42_left_eq : splitChild? row27658Orientation.signs box27658_4_gram42_run0 0 0 1 7 (-109591122317611) false = box27658_4_gram42_left := by decide +kernel

private def box27658_4_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram42_run0 0 0 1 7 (-109591122317611) true).map Grid.toRows)
private def box27658_4_gram42_right : Option (Grid 12) := box27658_4_gram42_rightRows.map Grid.ofRows
private theorem box27658_4_gram42_right_eq : splitChild? row27658Orientation.signs box27658_4_gram42_run0 0 0 1 7 (-109591122317611) true = box27658_4_gram42_right := by decide +kernel

private def box27658_4_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram42_left.bind (run row27658Orientation.signs 32 0x95629270954065bab6a59073b6219740b54065ba6197b296b0a5b284b184b084917481939073763265326132b28142514051b6909870847092708270b170917098409740b540321061976097b08490738073a052763254715271807150715321502121707310))).map Grid.toRows)
private def box27658_4_gram43_run0 : Option (Grid 12) := box27658_4_gram43_run0Rows.map Grid.ofRows
private theorem box27658_4_gram43_run0_eq : (box27658_4_gram42_left.bind (run row27658Orientation.signs 32 0x95629270954065bab6a59073b6219740b54065ba6197b296b0a5b284b184b084917481939073763265326132b28142514051b6909870847092708270b170917098409740b540321061976097b08490738073a052763254715271807150715321502121707310)) = box27658_4_gram43_run0 := by decide +kernel

private def box27658_4_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram43_run0.bind (run row27658Orientation.signs 19 0x95629270954065bab6a59073b6219740b54065ba6197b296b0a5b284b184b084917481939073))).map Grid.toRows)
private def box27658_4_gram43_run32 : Option (Grid 12) := box27658_4_gram43_run32Rows.map Grid.ofRows
private theorem box27658_4_gram43_run32_eq : (box27658_4_gram43_run0.bind (run row27658Orientation.signs 19 0x95629270954065bab6a59073b6219740b54065ba6197b296b0a5b284b184b084917481939073)) = box27658_4_gram43_run32 := by decide +kernel

private theorem box27658_4_gram43_run : box27658_4_gram42_left.bind (run row27658Orientation.signs 51 0x95629270954065bab6a59073b6219740b54065ba6197b296b0a5b284b184b084917481939073763265326132b28142514051b6909870847092708270b170917098409740b540321061976097b08490738073a052763254715271807150715321502121707310) = box27658_4_gram43_run32 :=
  run_from_eq row27658Orientation.signs 32 19 0x95629270954065bab6a59073b6219740b54065ba6197b296b0a5b284b184b084917481939073763265326132b28142514051b6909870847092708270b170917098409740b540321061976097b08490738073a052763254715271807150715321502121707310 box27658_4_gram43_run0_eq (box27658_4_gram43_run32_eq)

def box27658_4_gram43 : Tree 12 := .close 51 0x95629270954065bab6a59073b6219740b54065ba6197b296b0a5b284b184b084917481939073763265326132b28142514051b6909870847092708270b170917098409740b540321061976097b08490738073a052763254715271807150715321502121707310
private theorem box27658_4_gram43_checked : box27658_4_gram43.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram42_left = true :=
  Tree.checkToFrom_close_eq box27658_4_gram43_run (by decide +kernel)

private def box27658_4_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram42_right.bind (run row27658Orientation.signs 32 0x65939563956263529270954065ba905340515341b621b1704350b740b540954032106197b296b0a5b584b284b0848273907380739253a0527632b2818571847154714371827152714271507142519541532150213270917021707310))).map Grid.toRows)
private def box27658_4_gram44_run0 : Option (Grid 12) := box27658_4_gram44_run0Rows.map Grid.ofRows
private theorem box27658_4_gram44_run0_eq : (box27658_4_gram42_right.bind (run row27658Orientation.signs 32 0x65939563956263529270954065ba905340515341b621b1704350b740b540954032106197b296b0a5b584b284b0848273907380739253a0527632b2818571847154714371827152714271507142519541532150213270917021707310)) = box27658_4_gram44_run0 := by decide +kernel

private def box27658_4_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram44_run0.bind (run row27658Orientation.signs 14 0x65939563956263529270954065ba905340515341b621b1704350b740))).map Grid.toRows)
private def box27658_4_gram44_run32 : Option (Grid 12) := box27658_4_gram44_run32Rows.map Grid.ofRows
private theorem box27658_4_gram44_run32_eq : (box27658_4_gram44_run0.bind (run row27658Orientation.signs 14 0x65939563956263529270954065ba905340515341b621b1704350b740)) = box27658_4_gram44_run32 := by decide +kernel

private theorem box27658_4_gram44_run : box27658_4_gram42_right.bind (run row27658Orientation.signs 46 0x65939563956263529270954065ba905340515341b621b1704350b740b540954032106197b296b0a5b584b284b0848273907380739253a0527632b2818571847154714371827152714271507142519541532150213270917021707310) = box27658_4_gram44_run32 :=
  run_from_eq row27658Orientation.signs 32 14 0x65939563956263529270954065ba905340515341b621b1704350b740b540954032106197b296b0a5b584b284b0848273907380739253a0527632b2818571847154714371827152714271507142519541532150213270917021707310 box27658_4_gram44_run0_eq (box27658_4_gram44_run32_eq)

def box27658_4_gram44 : Tree 12 := .close 46 0x65939563956263529270954065ba905340515341b621b1704350b740b540954032106197b296b0a5b584b284b0848273907380739253a0527632b2818571847154714371827152714271507142519541532150213270917021707310
private theorem box27658_4_gram44_checked : box27658_4_gram44.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram42_right = true :=
  Tree.checkToFrom_close_eq box27658_4_gram44_run (by decide +kernel)

def box27658_4_gram42 : Tree 12 := .split 20 0x917497404051321052715071b2909270b17021709740b5402130b0845074b0838073407132707310 1 7 (-109591122317611) box27658_4_gram43 box27658_4_gram44
private theorem box27658_4_gram42_checked : box27658_4_gram42.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram41_left = true :=
  Tree.checkToFrom_split_eq box27658_4_gram42_run box27658_4_gram42_left_eq box27658_4_gram42_right_eq box27658_4_gram43_checked box27658_4_gram44_checked

private def box27658_4_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram41_right.bind (run row27658Orientation.signs 8 0x6120b384607376328071437032707310))).map Grid.toRows)
private def box27658_4_gram45_run0 : Option (Grid 12) := box27658_4_gram45_run0Rows.map Grid.ofRows
private theorem box27658_4_gram45_run0_eq : (box27658_4_gram41_right.bind (run row27658Orientation.signs 8 0x6120b384607376328071437032707310)) = box27658_4_gram45_run0 := by decide +kernel

private theorem box27658_4_gram45_run : box27658_4_gram41_right.bind (run row27658Orientation.signs 8 0x6120b384607376328071437032707310) = box27658_4_gram45_run0 :=
  box27658_4_gram45_run0_eq

private def box27658_4_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram45_run0 0 0 1 7 (-109591122317611) false).map Grid.toRows)
private def box27658_4_gram45_left : Option (Grid 12) := box27658_4_gram45_leftRows.map Grid.ofRows
private theorem box27658_4_gram45_left_eq : splitChild? row27658Orientation.signs box27658_4_gram45_run0 0 0 1 7 (-109591122317611) false = box27658_4_gram45_left := by decide +kernel

private def box27658_4_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram45_run0 0 0 1 7 (-109591122317611) true).map Grid.toRows)
private def box27658_4_gram45_right : Option (Grid 12) := box27658_4_gram45_rightRows.map Grid.ofRows
private theorem box27658_4_gram45_right_eq : splitChild? row27658Orientation.signs box27658_4_gram45_run0 0 0 1 7 (-109591122317611) true = box27658_4_gram45_right := by decide +kernel

private def box27658_4_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram45_left.bind (run row27658Orientation.signs 32 0x954065bab59390539540b184b0842174b193915390534051427095409174905350714251534150414031974095402130b384b0838471547143718071507140717310))).map Grid.toRows)
private def box27658_4_gram46_run0 : Option (Grid 12) := box27658_4_gram46_run0Rows.map Grid.ofRows
private theorem box27658_4_gram46_run0_eq : (box27658_4_gram45_left.bind (run row27658Orientation.signs 32 0x954065bab59390539540b184b0842174b193915390534051427095409174905350714251534150414031974095402130b384b0838471547143718071507140717310)) = box27658_4_gram46_run0 := by decide +kernel

private def box27658_4_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram46_run0.bind (run row27658Orientation.signs 1 0x9540))).map Grid.toRows)
private def box27658_4_gram46_run32 : Option (Grid 12) := box27658_4_gram46_run32Rows.map Grid.ofRows
private theorem box27658_4_gram46_run32_eq : (box27658_4_gram46_run0.bind (run row27658Orientation.signs 1 0x9540)) = box27658_4_gram46_run32 := by decide +kernel

private theorem box27658_4_gram46_run : box27658_4_gram45_left.bind (run row27658Orientation.signs 33 0x954065bab59390539540b184b0842174b193915390534051427095409174905350714251534150414031974095402130b384b0838471547143718071507140717310) = box27658_4_gram46_run32 :=
  run_from_eq row27658Orientation.signs 32 1 0x954065bab59390539540b184b0842174b193915390534051427095409174905350714251534150414031974095402130b384b0838471547143718071507140717310 box27658_4_gram46_run0_eq (box27658_4_gram46_run32_eq)

private def box27658_4_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram46_run32 0 0 0 7 (82437169621594) false).map Grid.toRows)
private def box27658_4_gram46_left : Option (Grid 12) := box27658_4_gram46_leftRows.map Grid.ofRows
private theorem box27658_4_gram46_left_eq : splitChild? row27658Orientation.signs box27658_4_gram46_run32 0 0 0 7 (82437169621594) false = box27658_4_gram46_left := by decide +kernel

private def box27658_4_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_4_gram46_run32 0 0 0 7 (82437169621594) true).map Grid.toRows)
private def box27658_4_gram46_right : Option (Grid 12) := box27658_4_gram46_rightRows.map Grid.ofRows
private theorem box27658_4_gram46_right_eq : splitChild? row27658Orientation.signs box27658_4_gram46_run32 0 0 0 7 (82437169621594) true = box27658_4_gram46_right := by decide +kernel

private def box27658_4_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram46_left.bind (run row27658Orientation.signs 32 0xb162b152615265bab5a6b296b6a5b284b593b352653242515341b62184709270827097409540b296b6a59073807365326132b28143718271527150714071b29092703270217097407310))).map Grid.toRows)
private def box27658_4_gram47_run0 : Option (Grid 12) := box27658_4_gram47_run0Rows.map Grid.ofRows
private theorem box27658_4_gram47_run0_eq : (box27658_4_gram46_left.bind (run row27658Orientation.signs 32 0xb162b152615265bab5a6b296b6a5b284b593b352653242515341b62184709270827097409540b296b6a59073807365326132b28143718271527150714071b29092703270217097407310)) = box27658_4_gram47_run0 := by decide +kernel

private def box27658_4_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram47_run0.bind (run row27658Orientation.signs 5 0xb162b152615265bab5a6))).map Grid.toRows)
private def box27658_4_gram47_run32 : Option (Grid 12) := box27658_4_gram47_run32Rows.map Grid.ofRows
private theorem box27658_4_gram47_run32_eq : (box27658_4_gram47_run0.bind (run row27658Orientation.signs 5 0xb162b152615265bab5a6)) = box27658_4_gram47_run32 := by decide +kernel

private theorem box27658_4_gram47_run : box27658_4_gram46_left.bind (run row27658Orientation.signs 37 0xb162b152615265bab5a6b296b6a5b284b593b352653242515341b62184709270827097409540b296b6a59073807365326132b28143718271527150714071b29092703270217097407310) = box27658_4_gram47_run32 :=
  run_from_eq row27658Orientation.signs 32 5 0xb162b152615265bab5a6b296b6a5b284b593b352653242515341b62184709270827097409540b296b6a59073807365326132b28143718271527150714071b29092703270217097407310 box27658_4_gram47_run0_eq (box27658_4_gram47_run32_eq)

def box27658_4_gram47 : Tree 12 := .close 37 0xb162b152615265bab5a6b296b6a5b284b593b352653242515341b62184709270827097409540b296b6a59073807365326132b28143718271527150714071b29092703270217097407310
private theorem box27658_4_gram47_checked : box27658_4_gram47.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram46_left = true :=
  Tree.checkToFrom_close_eq box27658_4_gram47_run (by decide +kernel)

private def box27658_4_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram46_right.bind (run row27658Orientation.signs 32 0x716565a3a352615276326132a32165baa3b96397a9b6a296b6a5b593527392536532a3515341217097409540213065ba6397a9b6b6a5a165b384b5936573527361739053763243715071534140314370327097407310))).map Grid.toRows)
private def box27658_4_gram48_run0 : Option (Grid 12) := box27658_4_gram48_run0Rows.map Grid.ofRows
private theorem box27658_4_gram48_run0_eq : (box27658_4_gram46_right.bind (run row27658Orientation.signs 32 0x716565a3a352615276326132a32165baa3b96397a9b6a296b6a5b593527392536532a3515341217097409540213065ba6397a9b6b6a5a165b384b5936573527361739053763243715071534140314370327097407310)) = box27658_4_gram48_run0 := by decide +kernel

private def box27658_4_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram48_run0.bind (run row27658Orientation.signs 11 0x716565a3a352615276326132a32165baa3b96397a9b6))).map Grid.toRows)
private def box27658_4_gram48_run32 : Option (Grid 12) := box27658_4_gram48_run32Rows.map Grid.ofRows
private theorem box27658_4_gram48_run32_eq : (box27658_4_gram48_run0.bind (run row27658Orientation.signs 11 0x716565a3a352615276326132a32165baa3b96397a9b6)) = box27658_4_gram48_run32 := by decide +kernel

private theorem box27658_4_gram48_run : box27658_4_gram46_right.bind (run row27658Orientation.signs 43 0x716565a3a352615276326132a32165baa3b96397a9b6a296b6a5b593527392536532a3515341217097409540213065ba6397a9b6b6a5a165b384b5936573527361739053763243715071534140314370327097407310) = box27658_4_gram48_run32 :=
  run_from_eq row27658Orientation.signs 32 11 0x716565a3a352615276326132a32165baa3b96397a9b6a296b6a5b593527392536532a3515341217097409540213065ba6397a9b6b6a5a165b384b5936573527361739053763243715071534140314370327097407310 box27658_4_gram48_run0_eq (box27658_4_gram48_run32_eq)

def box27658_4_gram48 : Tree 12 := .close 43 0x716565a3a352615276326132a32165baa3b96397a9b6a296b6a5b593527392536532a3515341217097409540213065ba6397a9b6b6a5a165b384b5936573527361739053763243715071534140314370327097407310
private theorem box27658_4_gram48_checked : box27658_4_gram48.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram46_right = true :=
  Tree.checkToFrom_close_eq box27658_4_gram48_run (by decide +kernel)

def box27658_4_gram46 : Tree 12 := .split 33 0x954065bab59390539540b184b0842174b193915390534051427095409174905350714251534150414031974095402130b384b0838471547143718071507140717310 0 7 (82437169621594) box27658_4_gram47 box27658_4_gram48
private theorem box27658_4_gram46_checked : box27658_4_gram46.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram45_left = true :=
  Tree.checkToFrom_split_eq box27658_4_gram46_run box27658_4_gram46_left_eq box27658_4_gram46_right_eq box27658_4_gram47_checked box27658_4_gram48_checked

private def box27658_4_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram45_right.bind (run row27658Orientation.signs 32 0xb2a5a265b59365939562b35263529270954065bab2969053b621927095406197b2a5b2849174b281a296b184b1939053915292704270a9509740b54095409140b384b08490534251405195409053a052653261328271527150715341b29092702170974095402130b0845074b08380738471547143715071407132707310))).map Grid.toRows)
private def box27658_4_gram49_run0 : Option (Grid 12) := box27658_4_gram49_run0Rows.map Grid.ofRows
private theorem box27658_4_gram49_run0_eq : (box27658_4_gram45_right.bind (run row27658Orientation.signs 32 0xb2a5a265b59365939562b35263529270954065bab2969053b621927095406197b2a5b2849174b281a296b184b1939053915292704270a9509740b54095409140b384b08490534251405195409053a052653261328271527150715341b29092702170974095402130b0845074b08380738471547143715071407132707310)) = box27658_4_gram49_run0 := by decide +kernel

private def box27658_4_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_4_gram49_run0.bind (run row27658Orientation.signs 31 0xb2a5a265b59365939562b35263529270954065bab2969053b621927095406197b2a5b2849174b281a296b184b1939053915292704270a9509740b5409540))).map Grid.toRows)
private def box27658_4_gram49_run32 : Option (Grid 12) := box27658_4_gram49_run32Rows.map Grid.ofRows
private theorem box27658_4_gram49_run32_eq : (box27658_4_gram49_run0.bind (run row27658Orientation.signs 31 0xb2a5a265b59365939562b35263529270954065bab2969053b621927095406197b2a5b2849174b281a296b184b1939053915292704270a9509740b5409540)) = box27658_4_gram49_run32 := by decide +kernel

private theorem box27658_4_gram49_run : box27658_4_gram45_right.bind (run row27658Orientation.signs 63 0xb2a5a265b59365939562b35263529270954065bab2969053b621927095406197b2a5b2849174b281a296b184b1939053915292704270a9509740b54095409140b384b08490534251405195409053a052653261328271527150715341b29092702170974095402130b0845074b08380738471547143715071407132707310) = box27658_4_gram49_run32 :=
  run_from_eq row27658Orientation.signs 32 31 0xb2a5a265b59365939562b35263529270954065bab2969053b621927095406197b2a5b2849174b281a296b184b1939053915292704270a9509740b54095409140b384b08490534251405195409053a052653261328271527150715341b29092702170974095402130b0845074b08380738471547143715071407132707310 box27658_4_gram49_run0_eq (box27658_4_gram49_run32_eq)

def box27658_4_gram49 : Tree 12 := .close 63 0xb2a5a265b59365939562b35263529270954065bab2969053b621927095406197b2a5b2849174b281a296b184b1939053915292704270a9509740b54095409140b384b08490534251405195409053a052653261328271527150715341b29092702170974095402130b0845074b08380738471547143715071407132707310
private theorem box27658_4_gram49_checked : box27658_4_gram49.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram45_right = true :=
  Tree.checkToFrom_close_eq box27658_4_gram49_run (by decide +kernel)

def box27658_4_gram45 : Tree 12 := .split 8 0x6120b384607376328071437032707310 1 7 (-109591122317611) box27658_4_gram46 box27658_4_gram49
private theorem box27658_4_gram45_checked : box27658_4_gram45.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram41_right = true :=
  Tree.checkToFrom_split_eq box27658_4_gram45_run box27658_4_gram45_left_eq box27658_4_gram45_right_eq box27658_4_gram46_checked box27658_4_gram49_checked

def box27658_4_gram41 : Tree 12 := .split 3 0xb38485415471 0 7 (76570603285805) box27658_4_gram42 box27658_4_gram45
private theorem box27658_4_gram41_checked : box27658_4_gram41.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram31_right = true :=
  Tree.checkToFrom_split_eq box27658_4_gram41_run box27658_4_gram41_left_eq box27658_4_gram41_right_eq box27658_4_gram42_checked box27658_4_gram45_checked

def box27658_4_gram31 : Tree 12 := .split 0 0x0 1 7 (-115490134553971) box27658_4_gram32 box27658_4_gram41
theorem box27658_4_gram31_checked : box27658_4_gram31.checkToFrom row27658Orientation.signs (fun _ => false) box27658_4_gram30_left = true :=
  Tree.checkToFrom_split_eq box27658_4_gram31_run box27658_4_gram31_left_eq box27658_4_gram31_right_eq box27658_4_gram32_checked box27658_4_gram41_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
