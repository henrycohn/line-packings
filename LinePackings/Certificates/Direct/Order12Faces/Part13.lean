module

public import LinePackings.Certificates.Direct.FaceCases
public import LinePackings.Certificates.Direct.Order12.Bank
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Ordered-face Gram exclusions for 12 lines

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12Faces
open Census Census.PackedDisk RankThreeGram

def case19838 : FaceCase 12 Order12.bounds tab12 where
  index := 19838
  code := ⟨"12 bcd,adef,afg,ahib,bjk,bklc,clJh,dgJi,dhJK,eLGHI,eIf,fJg",12,0x20500081402a100404041000401404145,[0x228404,0x6730805,0x8c03,0x1c613,0x1aca14,0x56bce15,0x44aebac0c28,0x551024,0x3c68ab4d238,0x4d5634,0x659444,0x5dda54,0x41c63,0x3e273,0xa46484,0x9c2a94,0x3a6c3,0x4ecc3,0x49ed3,0x5e4d3,0x426e3,0x4a2f3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨2, [0, 6, 8, 10], 2⟩,
    .sector ⟨6, [0, 14, 16, 2], 2⟩,
    .sector ⟨6, [14, 16, 2, 0], 2⟩,
    .sector ⟨6, [16, 2, 0, 14], 1⟩,
    .sector ⟨10, [2, 20, 22, 4], 2⟩,
    .sector ⟨18, [8, 23, 13, 15, 17], 4⟩,
    .sector ⟨18, [23, 13, 15, 17, 8], 2⟩,
    .sector ⟨18, [23, 13, 15, 17, 8], 3⟩]
  tree := .box (.close 2 0xb8718140)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case19980 : FaceCase 12 Order12.bounds tab12 where
  index := 19980
  code := ⟨"12 bcd,adef,afg,ahib,bjk,blc,clKh,dgK,dLj,eiLk,ejLGH,fIJKg",12,0xa85001284010100004041000401404145,[0x228404,0x6730805,0x8c03,0x1c613,0x1aca14,0x56bce15,0x8940c25,0x55a277d1028,0x78cd235,0x4d5c685d638,0x659444,0x5dda54,0x52483,0x4ea93,0x3aac3,0x56cc3,0x51ed3,0x5e8d3,0x4af03,0x5a713,0x52f23,0x5ab33]⟩
  orientation := .unsigned
  cuts := [.sector ⟨2, [0, 6, 8, 10], 2⟩,
    .sector ⟨4, [0, 10, 12], 2⟩,
    .sector ⟨6, [0, 14, 16, 2], 2⟩,
    .sector ⟨18, [8, 16, 23, 20], 1⟩,
    .sector ⟨20, [8, 18, 23, 13, 15], 3⟩,
    .sector ⟨22, [17, 19, 21, 12, 10], 3⟩,
    .fan ⟨22,17,19,21⟩,
    .fan ⟨22,19,21,12⟩]
  tree := .box (.close 4 0x8460864064a88496)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case20099 : FaceCase 12 Order12.bounds tab12 where
  index := 20099
  code := ⟨"12 bcd,adef,afg,ahib,bjkf,bekc,clh,dgK,dLj,eiLk,ejLHf,gIJK",12,0xa84001214010100004041000411404145,[0x228404,0x6730805,0x8c03,0x1c613,0x1aca14,0x56bce15,0x8940c25,0x29023,0x78cd235,0x25633,0x65a277d1448,0x5d5c685da58,0x52483,0x2a883,0x55693,0x4ea93,0x756cc4,0xbd1ed4,0x4af03,0x5a713,0x52f23,0x5ab33]⟩
  orientation := .unsigned
  cuts := [.sector ⟨6, [14, 16, 2, 0], 2⟩,
    .sector ⟨16, [6, 23, 18], 1⟩,
    .sector ⟨20, [23, 15, 10, 8, 18], 1⟩,
    .sector ⟨20, [23, 15, 10, 8, 18], 2⟩,
    .fan ⟨10,2,8,20⟩,
    .fan ⟨20,8,18,23⟩]
  tree := .box (.close 3 0xb1a4b154b173)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case20100 : FaceCase 12 Order12.bounds tab12 where
  index := 20100
  code := ⟨"12 bcd,adef,afg,ahib,bjkf,bekc,clh,dgK,dLj,eik,ejLHf,gIK",12,0x884001214010100004041000411404145,[0x228404,0x6730805,0x8c03,0x1c613,0x1aca14,0x56bce15,0x8940c25,0x29023,0x78cd235,0x25633,0x65a277d1448,0x5d5c685da58,0x52483,0x2a883,0x55693,0x4ea93,0x756cc4,0xbd1ed4,0x952f04,0xb56714]⟩
  orientation := .unsigned
  cuts := [.sector ⟨6, [14, 16, 2, 0], 2⟩,
    .sector ⟨16, [6, 23, 18], 1⟩,
    .sector ⟨20, [8, 18, 23, 15, 10], 2⟩,
    .sector ⟨20, [23, 15, 10, 8, 18], 1⟩,
    .sector ⟨20, [23, 15, 10, 8, 18], 2⟩,
    .fan ⟨10,2,8,20⟩]
  tree := .box (.close 3 0xb1a4b154b173)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case20263 : FaceCase 12 Order12.bounds tab12 where
  index := 20263
  code := ⟨"12 bcd,adef,afg,ahib,bjkf,belc,clJh,dgJi,dhJK,eGHI,eIl,fkg",12,0x40500080402a100404041000411404145,[0x228404,0x6730805,0x8c03,0x1c613,0x1aca14,0x56bce15,0x449b7ac0c28,0x29023,0x3c69664d238,0x25633,0x659444,0x5dda54,0x41c63,0x3e273,0xa46484,0x55a884,0xadd694,0x9c2a94,0x3a6c3,0x49ed3,0x426e3,0x4a2f3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨6, [14, 16, 2, 0], 2⟩,
    .sector ⟨8, [2, 18, 20, 10], 2⟩,
    .sector ⟨10, [2, 8, 22, 4], 2⟩,
    .sector ⟨12, [22, 19, 14, 4], 2⟩,
    .sector ⟨16, [14, 19, 21, 6], 2⟩,
    .sector ⟨18, [8, 13, 15, 17], 2⟩,
    .sector ⟨22, [20, 12, 10], 1⟩,
    .fan ⟨18,13,15,17⟩]
  tree := .box (.close 5 0xa697a987a687a974a7b1)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case20470 : FaceCase 12 Order12.bounds tab12 where
  index := 20470
  code := ⟨"12 bcd,adef,afg,ahieb,bdij,bkc,ckHI,dlG,dGje,eiL,fLg,hJK",12,0xa10000050010100214081000401444145,[0x228404,0x33ad38b0808,0x8c03,0x1c613,0x1aca14,0x2b612bbce18,0x20c23,0x154bc9026,0x1d233,0x133b55636,0x651444,0x5d5a54,0x835c64,0x22063,0x45273,0x7b2274,0x4a083,0x46693,0x7de8c4,0xad9cd4]⟩
  orientation := .signed 0x510338000000000000000000000000000220308000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,10,10,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,16,8,18,2⟩,⟨7,5,18,23,1⟩,⟨7,18,23,20,2⟩,⟨1,15,12,17,0⟩,⟨1,17,17,19,0⟩,⟨1,9,19,22,0⟩,⟨1,19,22,14,0⟩,⟨1,12,14,6,0⟩,⟨6,13,6,8,2⟩,⟨5,3,1,7,3⟩,⟨5,11,13,5,1⟩,⟨5,4,5,1,3⟩,⟨15,14,7,17,9⟩,⟨9,8,9,3,7⟩]
  cuts := [.sector ⟨6, [0, 14, 16, 8, 2], 2⟩,
    .sector ⟨6, [0, 14, 16, 8, 2], 3⟩]
  tree := .box (.close 1 0x4083)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case20471 : FaceCase 12 Order12.bounds tab12 where
  index := 20471
  code := ⟨"12 bcd,adef,afg,ahieb,bdij,bkc,ckHI,dlKG,dGje,eiL,fLHg,hJK",12,0xa10000250010100214081000401444145,[0x228404,0x33ad38b0808,0x8c03,0x1c613,0x1aca14,0x2b612bbce18,0x20c23,0x154bc9026,0x1d233,0x133b55636,0x651444,0x5d5a54,0x835c64,0x22063,0x45273,0x7b2274,0x4a083,0x46693,0x3e8c3,0x55cd3,0x56ce3,0x5e8f3]⟩
  orientation := .signed 0x510338000000000000000000000000000220308000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,10,10,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,16,8,18,2⟩,⟨7,5,18,23,1⟩,⟨7,21,23,20,2⟩,⟨10,18,20,12,4⟩,⟨1,15,12,17,0⟩,⟨1,17,17,19,0⟩,⟨1,9,19,22,0⟩,⟨1,20,22,14,0⟩,⟨1,12,14,6,0⟩,⟨6,13,6,8,2⟩,⟨5,3,1,7,3⟩,⟨5,11,13,5,1⟩,⟨5,4,5,1,3⟩,⟨15,14,7,17,9⟩,⟨9,8,9,3,7⟩,⟨20,19,21,14,13⟩]
  cuts := [.sector ⟨6, [0, 14, 16, 8, 2], 2⟩,
    .sector ⟨6, [0, 14, 16, 8, 2], 3⟩]
  tree := .box (.close 1 0x4083)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case20472 : FaceCase 12 Order12.bounds tab12 where
  index := 20472
  code := ⟨"12 bcd,adef,afg,ahieb,bdij,bkc,ckJl,dli,dhKe,eKGL,fIJg,gJh",12,0x214002850002100414001000401444145,[0x228404,0xceb30806,0x8c03,0x1c613,0x1aca14,0xadbbce16,0x20c23,0x5522fbc9028,0x1d233,0x4cece855638,0x651444,0x5d5a54,0x41c63,0x22063,0x45273,0x3e273,0x956084,0x8d2694,0x5a6c3,0x4e8c3,0x564d3,0x4aed3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨4, [0, 10, 12], 2⟩,
    .sector ⟨6, [0, 14, 16, 8, 2], 2⟩,
    .sector ⟨18, [8, 21, 13, 23], 2⟩,
    .sector ⟨20, [17, 19, 12, 10], 2⟩,
    .fan ⟨6,8,2,0⟩]
  tree := .box (.close 4 0x6480864060848043)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case20601 : FaceCase 12 Order12.bounds tab12 where
  index := 20601
  code := ⟨"12 bcd,adef,afg,ahieb,bdj,bkc,ckHI,dlG,dGj,eiL,fLg,hJK",12,0xa10000050010100204081000401444145,[0x228404,0x33ad38b0808,0x8c03,0x1c613,0x1aca14,0x2b612bbce18,0x20c23,0x154bc9026,0x1d233,0x133b55636,0x651444,0x5d5a54,0x835c64,0x44a064,0x8cd274,0x7b2274,0x7de8c4,0xad9cd4]⟩
  orientation := .signed 0x510338000000000000000000000000000220308000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,10,10,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,13,8,18,2⟩,⟨7,5,18,23,1⟩,⟨7,16,23,20,2⟩,⟨1,15,12,17,0⟩,⟨1,14,17,19,0⟩,⟨1,9,19,22,0⟩,⟨1,17,22,14,0⟩,⟨1,12,14,6,0⟩,⟨5,3,1,7,3⟩,⟨5,11,13,5,1⟩,⟨5,4,5,1,3⟩,⟨14,8,7,9,3⟩]
  cuts := [.sector ⟨6, [0, 14, 16, 8, 2], 2⟩,
    .fan ⟨6,8,2,0⟩]
  tree := .box (.close 1 0x4083)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case20602 : FaceCase 12 Order12.bounds tab12 where
  index := 20602
  code := ⟨"12 bcd,adef,afg,ahieb,bdj,bkc,ckHI,dlKG,dGj,eiL,fLHg,hJK",12,0xa10000250010100204081000401444145,[0x228404,0x33ad38b0808,0x8c03,0x1c613,0x1aca14,0x2b612bbce18,0x20c23,0x154bc9026,0x1d233,0x133b55636,0x651444,0x5d5a54,0x835c64,0x44a064,0x8cd274,0x7b2274,0x3e8c3,0x55cd3,0x56ce3,0x5e8f3]⟩
  orientation := .signed 0x510338000000000000000000000000000220308000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 [⟨0,2,0,2,4⟩,⟨0,7,2,10,0⟩,⟨0,10,10,4,0⟩,⟨0,1,4,0,2⟩,⟨2,6,6,2,0⟩,⟨7,13,8,18,2⟩,⟨7,5,18,23,1⟩,⟨7,19,23,20,2⟩,⟨10,16,20,12,4⟩,⟨1,15,12,17,0⟩,⟨1,14,17,19,0⟩,⟨1,9,19,22,0⟩,⟨1,18,22,14,0⟩,⟨1,12,14,6,0⟩,⟨5,3,1,7,3⟩,⟨5,11,13,5,1⟩,⟨5,4,5,1,3⟩,⟨14,8,7,9,3⟩,⟨18,17,21,14,13⟩]
  cuts := [.sector ⟨2, [0, 6, 8, 10], 2⟩,
    .sector ⟨6, [0, 14, 16, 8, 2], 2⟩]
  tree := .box (.close 1 0x4083)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case20680 : FaceCase 12 Order12.bounds tab12 where
  index := 20680
  code := ⟨"12 bcd,adef,afg,ahijb,bGk,blc,clEKh,dgKi,dhKj,diL,eGHI,fJg",12,0x205000a84010040404041008401404145,[0x228404,0x6730805,0x8c03,0x1c613,0x1aca14,0x56bce15,0x10dbc8c26,0x2ad38d1027,0xf3b31236,0x26b095d637,0x659444,0x5dda54,0x41c63,0x4a063,0x3e273,0x46673,0x51a83,0x32a93,0x3aac3,0x51ed3,0x42ae3,0x522f3]⟩
  orientation := .unsigned
  cuts := [.sector ⟨6, [14, 16, 18, 2, 0], 3⟩,
    .sector ⟨6, [16, 18, 2, 0, 14], 2⟩,
    .sector ⟨6, [18, 2, 0, 14, 16], 1⟩,
    .sector ⟨10, [2, 22, 4], 1⟩,
    .sector ⟨12, [22, 9, 21, 14, 4], 1⟩,
    .sector ⟨12, [22, 9, 21, 14, 4], 3⟩,
    .sector ⟨18, [16, 23, 6], 1⟩,
    .sector ⟨20, [8, 13, 15, 17], 3⟩,
    .fan ⟨16,18,6,14⟩,
    .fan ⟨20,8,13,15⟩]
  tree := .box (.close 5 0xb497948794b1b4818471)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

def case20686 : FaceCase 12 Order12.bounds tab12 where
  index := 20686
  code := ⟨"12 bcd,adef,afg,ahijb,bGkl,blc,cEh,dgi,dhKj,diKL,eIJ,eJf",12,0x201402804010040404041008401404145,[0x228404,0x6730805,0x8c03,0x1c613,0x1aca14,0x56bce15,0x434abbc8c28,0x559024,0x3ceca231238,0x4dd634,0x41c63,0x4a063,0x3e273,0x46673,0x148bda85,0xb4e884,0xc742a95,0xacae94,0x4ab03,0x52713]⟩
  orientation := .unsigned
  cuts := [.sector ⟨2, [0, 6, 8, 10], 2⟩,
    .sector ⟨6, [0, 14, 16, 18, 2], 1⟩,
    .sector ⟨6, [0, 14, 16, 18, 2], 2⟩,
    .sector ⟨8, [2, 13, 20, 22], 2⟩,
    .sector ⟨16, [14, 21, 18, 6], 1⟩,
    .fan ⟨16,18,6,14⟩,
    .fan ⟨18,6,16,21⟩]
  tree := .box (.close 4 0x70a3a793a083a041)
  rotationVerified := by decide +kernel
  signsValid := by decide +kernel
  cutsValid := by decide +kernel
  checked := by decide +kernel

end LinePackings.DirectSubgraphs.Order12Faces
