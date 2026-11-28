module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0342

private def images : List Nat := [
  0x466c2244a79c53598114118f149860450453c5371011419ab1100672a1262620232467a84864d24044c253cc81009062a4f140c024d8e4acc40090c8494f31002431f154c0e3091369571310024324f544ca100926262f0008c899ea1216e9c0cc100897008c99a2a1204e3009353229110066225053d5261011119c94c984044c253cc20115093d0d7008c91a2a121840090f849479204023d8a89e440090c7414764dc40244682e3361009119cb3004a9ba292313261011119cb100ce9222c22a3261009119cb9284023d8989c114900f3094d8494403c46625f2510111198964944044c243e325100f3090d1180453a12624040090c741477ce081340659540232428b8c83080453a4d441f1490123094d4cdc4044466ad4023a628b4c852251788ad3000233a648b50a7cd84044465a592510103090f7c944040c243444019889414e008cc9122e428c81008e62a133288014a086bc5369811511c932880149c88344c200d172e6912880345cc9a4536101171969130803466b4bcc8100928a9ed310024326f545b17c94701123138c02464c4ac44019cc9ad3111006731734c4440198a9c52f320402424a7b62023a625b4c882db370c0449cc40090c9c14f6cd42045c449c46011d09a56d0454203d8449e515080f611271100672a296498023a625c0c81180463a295cd4023a229b4c803db051c0448cc40094c7c5330388c9986b820c8100907aa4d130c024de98ad1250811711871100672a696458a20051921e7118046426972cc81008e92a0d9808c899ea120ca100928a5ed008d0991af4280a2004f821a731002431f25444e300904b26b1100672933646124080f61147008cc8926e42844019ca4c5925008c88a6e3204033a688b08a11006621f254044019888c94f008ce991b04284c30091929e9]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13680 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 1, 5, 6, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13681 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 5, 6, 5, 2, 0, 1] 5 22 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13682 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 5, 6, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13683 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 6, 5, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13684 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 6, 6, 5, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13685 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 3, 0, 0, 6, 6, 5, 2, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (19, 0x5cadd172b7c54ea80b680849d6e12459040917102460182340f022c0c2440c6b202dac008142c0c22406033c101da031410040e2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13686 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 3, 0, 0, 6, 6, 5, 2, 0, 1] 3 6 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (14, 0x2c20c4ac5fa289cbc98f772547088d0fa20219c7a8f01c5bd40402c101a246c2fd08133467158)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13687 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 1, 0, 3, 0, 0, 6, 6, 5, 2, 0, 1] 2 3 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (22, 0x315ec4e8e1639ac9cdc8113581cc6c2ec1b1594cb2fc315c80c57210c39542d9ca2fa844180640f01d40c1e30c673c2d9cd0313c80c1e20600a80c4f1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13688 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 3, 0, 0, 6, 6, 5, 2, 0, 1] 3 5 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (16, 0x39ac7498f1142621d0528e3c5a386c2e41b1590fb2990b66f449aea123c8cf17473c5d200c1db0403ec0c4ef)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13689 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 3, 0, 0, 6, 6, 5, 2, 0, 1] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (22, 0x5a1fd560dd7573461519af1c5df54ce181734e130605289cf9426b74e9ae53063e254710951c0102465288fa49a50c717461c5c051e783479e09147e1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13690 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 0, 6, 6, 5, 2, 0, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13691 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 0, 6, 6, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13692 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 0, 6, 6, 5, 2, 0, 1] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (6, 0x6719199529b6317d9803c75e0371707ca)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13693 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 6, 6, 5, 2, 0, 1] 5 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13694 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 6, 6, 5, 2, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13695 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 6, 6, 5, 2, 0, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13696 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 4, 0, 6, 6, 5, 2, 0, 1] 2 3 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (2, 0x681ee9a07e6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13697 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 4, 0, 6, 6, 5, 2, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (23, 0xc575883346e059c07e1901c8823722091f566a7aa4e5e606d768a786c2e9721f29d4111721f35c87cf721f31c87ce721f41c52196f183c0c1de6c003dac073)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13698 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 4, 0, 6, 6, 5, 2, 0, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13699 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 4, 0, 6, 6, 5, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13700 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 2, 0, 4, 0, 6, 6, 5, 2, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (74, 0x986456ae78fab9d8899b24263dd2b04149867b2ae9bdaba63aa0ff89c730e71cc42343da301628c0592301638164569a78f39a0f651c4a9c731671cc69c75363018e8c06423018fa5214688ca78c066a3019ba11ee88dcf09e87be71d3c7d5c1e619b49867006c2fa9613166d81a946752472b08e0006300378c00f2300398c00e23003d7d5c36619b6925d62584059467564975b91caca380048c010e300488c0116300448c0125c53598b4efc491246f25a224b256f25a624b27030860101d60313f00c3cd8704621717d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13701 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 2, 0, 4, 0, 6, 6, 5, 2, 0, 1] 3 6 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (35, 0x2ae7649e87a62d3904c18eeae9959c751a24ba639a04e71d4e892ea27a1f19c74f62d3f6892832059b683107a059b4720f61c83d7720f65f56767a8195ea06d1b0b85d4110720e89c83a4720e85c83a3720e95c523c6f1a540c1d2ae03b1ac071)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13702 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 2, 0, 4, 0, 6, 6, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13703 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 4, 0, 6, 6, 5, 2, 0, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13704 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 3, 0, 4, 0, 6, 6, 5, 2, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (27, 0x2fd122bc1cc8e6b6d263dd8e6b6c2343f2ed0a11ea3c6e1812b11394d608a1b0c00204ceb6d0705ca5a1729705474eb5628849d3a124496d58a0b2a8580c228060338101d9031416c4552)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13705 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 3, 0, 4, 0, 6, 6, 5, 2, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (10, 0x3581d06c2f0315c7c2d9cb030790d606c1b0b9c2d9be0b66f00c1dd)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13706 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 4, 0, 6, 6, 5, 2, 0, 1] 3 4 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (20, 0xbf3bfeecd5149a52ee18a7c357985cd214c1810e6ae9509ad93a6b84c18f4e6ae839ab98e6ae7bb365d26947b86206e183749a51b0480b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13707 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 4, 0, 6, 6, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13708 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 4, 0, 6, 6, 5, 2, 0, 1] 7 127 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (16, 0x60202aecddb49a4fee17e8b85e971d7c9c120d710d3ec8a3aae178db1394f28ea4b85c73228e8c75db310ae6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13709 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 0, 6, 6, 5, 2, 0, 1] 5 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13710 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 6, 6, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13711 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 0, 6, 6, 5, 2, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (1, 0x332939)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13712 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 8, 5, 0, 6, 6, 5, 2, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 22 [
      (6, 0xd368898c62b631ad58c9a2d10efb3c099)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13713 : ∃ w, groupOk (mkPar 10 4) tab10 300 [8, 5, 0, 6, 6, 5, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13714 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 0, 6, 6, 5, 2, 0, 1] 9 254 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13715 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 6, 6, 5, 2, 0, 1] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13716 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 0, 1, 3, 6, 6, 5, 2, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13717 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 0, 1, 3, 6, 6, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13718 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 3, 6, 6, 5, 2, 0, 1] 5 23 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13719 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 1, 3, 6, 6, 5, 2, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0342
