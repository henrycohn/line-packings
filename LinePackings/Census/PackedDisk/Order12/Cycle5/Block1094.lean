module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1094

private def images : List Nat := [
  0x9b034aa55dd2e7a056a2a20232679b01651222451e76c850302ea23aa97a0ca102d0232b314aa034149711964b8166126255227838923028a122cd029e6122456d2f092888102ee342ad4b8156126255a27bc04e302aa23269a20ca102ce2327100a6e232a74aef08bc56a2a602312720275625c71aef043cca102d0232b3011461220f6caf52013674d833c68a20136646833be4a33982012145225712986011177425401246121cd5c2d4654c400ad2429f165a60238558190a2013664e833c5ea1298601249742f4a34c8102ce22a71121460121663a7501246121d76c17501202349576a1f475660230d6509101220401953732d4011c811a8d84aca0118811a4b742f41224034155711962013664dc35d6065098601249742f4725928128201acb00a48351ebbb4b112a4401997839350128a1222db3cf3450ca102ce23271aba60230d650910101f2322a56dd70101b034aa55dd2e732a0240579190a04954309f6444ad501e6122456d2f083aa0230d6509121017033a456de88142a0339166115203a60230d45091012ac02311571a12409860124b742f4819820124f52297122e0341537119422a4012195819d601ae244891a298e101b2341057d2ca301e812a456d2d0012e2550cd9220e101e822a476d2d0009460120963ab2bc8c81028c22a2fa48c8102cc22a2f93c56a2a2023127742a0230d650912121460121463a76834c81024e22a9743450302ca23a9364c0e30aa4442eb5cc0e30aa4442ed9adb0adcc57a0409c5eaa5c456a0c00552e232035de46355820120f52256a8093b392c89c6b159860110b74254151460120963ad215e04019537328834d82011d45221613d003495481196638c400a9042a571490401950732d482db2b54c57a040048ca12094b31d0151460111663a12440ca1024e23297838c81024c22a979bac0230d4509106a050302ca23a7583ac0230d45091263ac0240559190a545f2a5c456a0c082db2adcc57a04064e2aa5c457a0c034a80121d1511966881681aa474d2b6881781aa474d2b545f2bd4456a0c06981240ae45522f059e2550c56a250aa04e302ca232338081671aa464d2b8181240ae4551ed032b0238cbbc9028204e302ca232755c04e302c8232935b81030aa444aed9b00e30aa4442eb9b84c302c822a919c56eb54c56a0409c56eadcc56a040011c811a4b836f483972b54c56a040202f57266b19e2c202b36262b19df600a2c22aa79a6ee93450302aa239378cdeaa5c456a0c034104009d45327685c4e3026a23135ab8c40099242a36122440199583aca448ca102ce23234bc5ea954456a0c064ea0238578190a,
  0x8d3adc8f8214c8090e302ca23275142a401953732c890950302ac23937990156392685d6374ee0230d450910490179b222551e7332820120f5225689013b31267556361a0400a92429f7919c81028c22a3789017a29e2449a7999c40099042a967009030aea449b541a0a102ce2327441a0a1028e23277a80566122853cf312aa60120963af241a0a1028e232d2819c81024c22a9740950302cc23ab290817a21e4544eda081642a2464cef75a60230d450910342c40099242a8e5090c202d033a746a050302ca23a93730903024a1229782888102cc33a75010ca122d26d1f1b4414511e2449a7934c81028e22ad143c56a2a202326764c1651222451e793450302ea23aa943cca10290232d363aa0240579190a4b9928128201acba8057819a893cab051a6122055cace7190400ad45323380946012766393550a44019978393550a0401ab773133a0208119b692caf6c856a21e022a2700a964362b2bcf34cc1661222551e78d814511e2449a74d41361222559e7]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g43760 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 6, 4, 0, 6, 4, 1, 0, 1, 0, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (33, 0xfc5aa0ec5af036ad70da26a08d7a608d77205c83900efe600efef0ce10b0b5ffd0a50bb00efe500efe300efed09b63400ed8b08d97e07649707649608d96f07649506ecb900ed8a05c93a04b6ce036c5400efe202661000ef6a01632501632400ef69)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g43761 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 6, 4, 0, 6, 4, 1, 0, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g43762 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 6, 4, 0, 6, 4, 1, 0, 1, 0, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (71, 0x167ee39d1ec3bc7c639d3443a3bf40166dc39d1e9380a1b370dca36e83824d25a356e2324d24c32ef5a34ecf5332a1132ef5431e93730aac926135a2616c62f4e952f31eb14c7ad2e12b32d61212c98dd2b472a2aee8029e29228c6042764b226197325683824d2461a526423718d1a525c22f33a21522e21522a1a526020f18b1a525420f18d1a52481f733a1dbda21dbd961ebcee1dbd4e1cbd5e1cbd651b521b1b521c18c62e1a540019712b18c630179d7e179d7c1646d315f12b14d075138eb6110a4b108957110a4d120e46110a49108aa0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g43763 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 6, 4, 0, 6, 4, 1, 0, 1, 0, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g43764 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 3, 0, 6, 4, 0, 6, 4, 1, 0, 1, 0, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (91, 0xefb60da26c00efc200efc872ed670b60060a50bc715eba00efc100efc709b63600ed806f72ac00ed853d53680a6531576cd700ed7e55661800ef6200ef5e00ef615c574970eb426f72786e6a816d5afd6c4ac46b26fa6063e06ae97369217368b6e964418a67e72b666b9c65ecfc64417f60696d63c79c62226061ea4c6069695f4dbb5eafb35d89625c5d785be33a55668a5566675adc1d59784358f533575a8f56f6c35565fa54697b5372dc5242a451f3675061cd51f3664f73e75061d24f73e348304c44dc044e6f344d90844754ef4675f94c0f544b04df4ad00049e8b1482a154754324675ea45d43f44c3e24373b5424ff5410c6240826c3f1b203e1da23e1b3c3e1dba3c72043d4fa63c7201)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g43765 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 0, 6, 4, 0, 6, 4, 1, 0, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g43766 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 3, 0, 6, 4, 0, 6, 4, 1, 0, 1, 0, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x91565594ed548fdd8982c77a82c7ce80cc5782c7799389f5923dc8915e8c908d148fdbba8e71867e58ad7b72287e58ae7b72297e58ac7b722723719723718c8df3458df3437a57bd7a57b923719623718a8c784d7877367773e87773e48b5b028b5b041ebcef8b5aca8b5acb8a420e89e9e488f65773644719712f19712e73646c7e51797e512f79d66565dc1375dc18875c1679d57679d57779deb879de6f7a57bc79d7dd75da8875dc0e86303485c218840d0e7cddb97cdd9974cf227cdd927cddb283c0d774cefe82ce71818a5f82cd0e818a3382cca7818a3280cc7480cdd67f432b7e5eeb7d8d207cdbbb7b72057a57bb75d17023719179d0df78773775d1717773de75d1ba76f6d575d16174cc147363ba19712d75d16274cc137363e9),
      (5, 0x9156568e70b463c7f88e70ca924032)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g43767 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 6, 4, 0, 6, 4, 1, 0, 1, 0, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g43768 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 6, 4, 0, 6, 4, 1, 0, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g43769 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 6, 4, 0, 6, 4, 1, 0, 1, 0, 1] 8 255 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (16, 0x2568a797d21d25683924d2807a57ba2371909675fe7773dc95f59b18c69c19712a18c6a3110a89110aa5108a89108aa5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g43770 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 4, 0, 6, 4, 1, 0, 1, 0, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g43771 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 4, 0, 6, 4, 1, 0, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g43772 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 4, 0, 6, 4, 1, 0, 1, 0, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (6, 0x99999b9a63eb984a6e99a7ef0369049849ee)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g43773 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 8, 7, 4, 0, 6, 4, 1, 0, 1, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (17, 0xa5935ea42cb2a42cb9a36ae4a26aafa1b6b4a0b02b9a63bb9a63b79f69eb9e2d689a68da9a68d29de9969c1d5f9c1d669b667e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g43774 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 8, 7, 4, 0, 6, 4, 1, 0, 1, 0, 1] 6 62 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (26, 0xb0b19db0b1a2a36ae2a26ab160697ca0b02daf4f71af3436aeeb11aeeb10a36adf7a57bead5be6ad5be7ad5df6ac63a8abe435aa26d3a94bf7a94bf8a0b02ca8aca0a731a0a69b1aa69b187e3715)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g43775 : ∃ w, groupOk (mkPar 12 5) tab12 300 [8, 7, 4, 0, 6, 4, 1, 0, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g43776 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 4, 0, 6, 4, 1, 0, 1, 0, 1] 10 766 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (1, 0x99ad14)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g43777 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 6, 4, 1, 0, 1, 0, 1] 8 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g43778 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 4, 1, 0, 1, 0, 1] 5 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g43779 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 0, 4, 6, 4, 1, 0, 1, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g43780 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 4, 6, 4, 1, 0, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g43781 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 4, 6, 4, 1, 0, 1, 0, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g43782 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 4, 6, 4, 1, 0, 1, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g43783 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 4, 6, 4, 1, 0, 1, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g43784 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 4, 6, 4, 1, 0, 1, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g43785 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 6, 4, 1, 0, 1, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g43786 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 0, 1, 1, 4, 6, 4, 1, 0, 1, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g43787 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 0, 1, 1, 4, 6, 4, 1, 0, 1, 0, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g43788 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 1, 4, 6, 4, 1, 0, 1, 0, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g43789 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 1, 4, 6, 4, 1, 0, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g43790 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 1, 4, 6, 4, 1, 0, 1, 0, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g43791 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 1, 4, 6, 4, 1, 0, 1, 0, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g43792 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 1, 4, 6, 4, 1, 0, 1, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g43793 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 4, 6, 4, 1, 0, 1, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g43794 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 4, 6, 4, 1, 0, 1, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g43795 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 4, 6, 4, 1, 0, 1, 0, 1] 3 5 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (1, 0xb18e29)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g43796 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 6, 4, 1, 0, 1, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g43797 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 5, 6, 4, 1, 0, 1, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g43798 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 5, 6, 4, 1, 0, 1, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g43799 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 6, 4, 1, 0, 1, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1094
