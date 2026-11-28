module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0524

private def images : List Nat := [
  0xab004bce2a79c69a3004bce2a79c69032972090f54a06bae740184c2220e9c6f41180e4114ca2e760184c2220e8d2f20184a221cc5ceb7118104118e9aeb60184c2220e5d6760184c2220e02e740184c2220e9da340184a221cc8d2f31180e4114c9c6f51180e4114c652f20184a2220e72eb60184c22250656760184a2220e82eb7118124118e64ef40184a2220e74eb7118104114c011961290e342b2a2880946e2435e7011d61291034a8c849b73081571148011941290e342d220048619d455a70122160288e3329240804b522a99ded2004855a3479e6c200485323679e752004a63a7689d351229150093b31c693db73081581148a4942646c023927435f71181451212836f5308137114861006b466eaac6933ad40204c22a50009122199455a2e9b880b26a6835637d102546c023267a490253ec0232278a880a3ee2449a78b080b26667556340804a424ab3ced40804942eaa3ced12254038ca23237a288093ee2441a7009142199154ece12254038ca232d0019d6209516524882040b566672cad01196309157424a1225750091a31c6449b711814511d01008a44a8fb360640804b51ea89db240804a5dea89db20091221994546ce40804a49ea89db733ab60204c22a50009162199154eaeac0c0b36647246bab8c0b4e246246b74eb73004d8214400914219965466eb38c0a4e246246b51002a46e8934ef82040956e453ced01152130d043ab651002a32c893cf1009142199155a6e01152130d043ad412212038ca232d592040a42e453ced]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20960 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 7, 5, 2, 0, 4, 2, 0, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20961 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 8, 7, 5, 2, 0, 4, 2, 0, 3, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (96, 0x324523917104cbe329673b51c158991719322d2a645a24e7838991715322e18512294a8b3e0e6fb00c917a545ba492c5e1448cc722d20d9de346a97688d52111aa22235430324548497604cbe2a125db424acc7d1b8104dbda09b7a4136f26e548cdca911f46f9372b366e5668289141f45940737d6786030e8acd9c96370a245a6e532cdca651b95d8372bae6e5758109098e45a53536f63c6ee0cc94d0e45c6308dc0391898bfacf96c6262ba0f6534e6c99bdb121de1243bc4446de41090e0e45c5212a463c6fa478df50192331c8b4c367794669b78bc5a8178b4e2af0700c91408c561132f8e231684462d007929a0c24261848483090a06121c0c24361448a8252ff839bed04244c0648b400a640014c9),
      (19, 0x84848722d11a9b7a5b6f6ebcfb8d79f722eb54304243639170c84a912db7b25b6f800648d0722d18d9de459df64af4321470832a4525)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20962 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 8, 7, 5, 2, 0, 4, 2, 0, 3, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20963 : ∃ w, groupOk (mkPar 12 5) tab12 300 [8, 7, 5, 2, 0, 4, 2, 0, 3, 1, 0] 8 127 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (96, 0x761fc6ec3f79d87f83b107f7620f4ec4231d0597ba0b2a741686e63b65cc76bb98ed8700f56e01e95c03e4378a9d6f1530de2a79d87f23b0fdf761fe2ec4201d883dbb108d741660e82cadd05a2398ec2731d80e63b05c03d63807a6700f92e63ba1c03d3b789da6f13aade276dbc4953c0671761fcaec3f81d87f93b10817620f8ec4239d0598ba0b2c74168aec3f99d87f0bb0ff3762104ec41f5d8847ba0b3274165ae82d19cc769398ed0731da2e01eb5c03d43807ca6f1506de29e1bc5423012ed602628cb2501809783013176d9286c04be18098eb6c9476025dec04c59add8b3012f76026386e5d198097730168c69b30accf82d8098ab2c93f6025e2c04c60462b13012f9602612c672818098f001463),
      (9, 0x3b0fe2761fbaec3fbdd883f3b1079762116e82cb9d0594ba0b42)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20964 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 5, 2, 0, 4, 2, 0, 3, 1, 0] 9 94 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (29, 0x480c098e1b77143706106f7420e2a841c571c36de342e5450dc2841bd70436861c711438e1b871bc71016a61c714c20dec841bdb043786086f8410df2821bdf0438920870cc10e2080013cfc1901f42e5bd864e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20965 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 4, 2, 0, 3, 1, 0] 8 14 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (6, 0x2546a3ca8d49951a912630564c60b498c46)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20966 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 4, 2, 0, 3, 1, 0] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20967 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 3, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20968 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 0, 0, 1, 4, 2, 0, 3, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20969 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 0, 1, 4, 2, 0, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20970 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 0, 0, 1, 4, 2, 0, 3, 1, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20971 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 1, 4, 2, 0, 3, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20972 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 4, 2, 0, 3, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20973 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 0, 1, 4, 2, 0, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20974 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 0, 1, 4, 2, 0, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20975 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 4, 2, 0, 3, 1, 0] 5 23 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20976 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 4, 2, 0, 3, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20977 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 0, 1, 0, 1, 4, 2, 0, 3, 1, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20978 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 1, 4, 2, 0, 3, 1, 0] 5 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20979 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 1, 4, 2, 0, 3, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20980 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 1, 4, 2, 0, 3, 1, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20981 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 4, 2, 0, 3, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20982 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 4, 2, 0, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20983 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 4, 2, 0, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20984 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 4, 2, 0, 1, 4, 2, 0, 3, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20985 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 4, 2, 0, 1, 4, 2, 0, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20986 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 2, 0, 1, 4, 2, 0, 3, 1, 0] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20987 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 4, 2, 0, 1, 4, 2, 0, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20988 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 4, 2, 0, 1, 4, 2, 0, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20989 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 4, 2, 0, 1, 4, 2, 0, 3, 1, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20990 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 1, 4, 2, 0, 3, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20991 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 1, 4, 2, 0, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20992 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 5, 2, 0, 1, 4, 2, 0, 3, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20993 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 5, 2, 0, 1, 4, 2, 0, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20994 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 1, 4, 2, 0, 3, 1, 0] 8 191 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20995 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 4, 2, 0, 3, 1, 0] 6 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20996 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 4, 2, 0, 3, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20997 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 4, 2, 0, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20998 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 4, 2, 0, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g20999 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 4, 2, 0, 3, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0524
